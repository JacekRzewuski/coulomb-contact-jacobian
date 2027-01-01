// Interval exclusion for the raw tied-pad Euclidean coefficient.
// Compile in binary64, round-to-nearest with correctly rounded sqrt, no fast math
// or contractions. Each elementary endpoint is padded by one representable step.
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <filesystem>
#include <iomanip>
#include <string>
#include <cfenv>
#include <limits>
#include <stdexcept>
#include <vector>
using std::min;
using std::max;
static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8);
using Bits = std::uint64_t;
inline double up(double x) {
    if (!std::isfinite(x) || x==std::numeric_limits<double>::max())
        throw std::runtime_error("nonfinite endpoint");
    if (x==0) return std::numeric_limits<double>::denorm_min();
    return std::bit_cast<double>(std::bit_cast<Bits>(x)+(x>0?1:Bits(-1)));
}
inline double dn(double x) { return -up(-x); }
struct I {
    double l,h;
    I(double a=0):l(a),h(a){}
    I(double a,double b):l(a),h(b){}
    double mid()const{return (l+h)*.5;}
    double width()const{return h-l;}
    double mag()const{return max(std::abs(l),std::abs(h));}
    bool zero()const{return l<=0 && h>=0;}
    bool cut(I b){l=max(l,b.l);h=min(h,b.h);return l<=h;}
    bool inside(I b)const{return b.l<l && h<b.h;}
};
inline I hull(I a,I b){return {min(a.l,b.l),max(a.h,b.h)};}
inline I operator+(I a,I b){return {dn(a.l+b.l),up(a.h+b.h)};}
inline I operator-(I a){return {-a.h,-a.l};}
inline I operator-(I a,I b){return a+(-b);}
inline I operator*(I a,I b){
    double p=a.l*b.l, q=a.l*b.h, s=a.h*b.l,t=a.h*b.h;
    return {dn(min(min(p,q),min(s,t))),up(max(max(p,q),max(s,t)))};
}
inline I sq(I x){return {x.zero()?0:dn(min(x.l*x.l,x.h*x.h)),up(x.mag()*x.mag())};}
inline I inv(I a){
    if(a.zero()) throw std::runtime_error("zero divisor");
    return {dn(1/a.h),up(1/a.l)};
}
inline I operator/(I a,I b){return a*inv(b);}
inline I root(I a){
    if(a.l<=0) throw std::runtime_error("nonpositive radicand");
    return {dn(std::sqrt(a.l)),up(std::sqrt(a.h))};
}
constexpr int N=5;
using Box=std::array<I,N>;
using Mat=std::array<Box,N>;
struct Jet {
    I v;
    Box d{};
    Jet(I x=0):v(x){}
    Jet(double a):v(a){}
    Jet(I a,int i):v(a){d[i]=1;}
};
Jet operator+(const Jet&a,const Jet&b){
    Jet c(a.v+b.v);
    for(int j=0;j<N;j++) c.d[j]=a.d[j]+b.d[j];
    return c;
}
Jet operator-(const Jet&a){
    Jet c(-a.v);
    for(int j=0;j<N;j++) c.d[j]=-a.d[j];
    return c;
}
Jet operator-(const Jet&a,const Jet&b){return a+(-b);}
Jet operator*(const Jet&a,const Jet&b){
    Jet c(a.v*b.v);
    for(int j=0;j<N;j++) c.d[j]=a.d[j]*b.v+a.v*b.d[j];
    return c;
}
Jet sq(const Jet&a){
    Jet c(sq(a.v));
    for(int j=0;j<N;j++) c.d[j]=2*a.v*a.d[j];
    return c;
}
Jet rsqrt(const Jet&a){
    Jet c(inv(root(a.v)));
    I e=-.5*c.v/a.v;
    for(int j=0;j<N;j++) c.d[j]=e*a.d[j];
    return c;
}
enum Mode{Slide,Rim,Inner};
struct Values {
    Box f;
    Mat jac;
    I U,V,T,S,slope;
};
// h grad U = grad V on the stratum. At a rim, replace the two free
// derivatives at contact 1 by the tangential derivative and rim equation.
Values systemAt(I r,const Box &b,Mode mode,bool boundary) {
    Values out{};
    Jet x(b[0],0), w(b[1],1), y(b[2],2), v(b[3],3), h(b[4],4);
    I d=1-r, L=1+2*r, a=(1+r)/L, g=2*a*(1-a);
    Jet W=w+v, P=Jet(a)*W, u=1-Jet(r)*x, z=1-Jet(r)*y;
    Jet t=sq(u)+sq(w), s=sq(z)+sq(v), i=rsqrt(t), j=mode==Slide?rsqrt(s):Jet(1);
    Jet A=x-1+u*i,B=w*(1-i)-P,D=mode==Slide?y-1+z*j:Jet(d)*y,E=v*(1-j)-P;
    Jet C=(Jet(d)*x*w-P*u)*i*i*i, H=(Jet(d)*y*v-P*z)*j*j*j;
    Jet U=sq(x)+sq(y)+sq(w)+sq(v)-Jet(g)*sq(W),V=sq(A)+sq(B)+sq(D)+sq(E);
    Jet F=A-Jet(r)*w*C-h*x, G=B-u*C-Jet(a)*(B+E)-h*(w-Jet(g)*W);
    Jet K=(Jet(sq(d))-h)*y, J=-Jet(a)*(B+E)-h*(v-Jet(g)*W);
    if(mode==Slide){K=D-Jet(r)*v*H-h*y; J=J+E-z*H;}
    if(mode==Rim){K=v*K+Jet(r)*z*J;J=s-1;}
    Jet eq[]={F,G,K,J,boundary?V-1:h*U-3*V};
    for(int n=0;n<N;n++){out.f[n]=eq[n].v;out.jac[n]=eq[n].d;}
    out.U=U.v;out.V=V.v;out.T=t.v;out.S=s.v;
    if(!h.v.zero() && (mode!=Rim || !v.v.zero())){
        I da=-inv(sq(L)), dg=2*da*(1-2*a);
        I Vr=-2*(x.v*w.v*C.v+da*W.v*(B.v+E.v));
        if(mode==Slide)Vr=Vr-2*y.v*v.v*H.v;
        else Vr=Vr-2*y.v*D.v;
        if(mode==Rim) Vr=Vr+2*y.v*z.v*(-a*(B.v+E.v)-h.v*(v.v-g*W.v))/v.v;
        out.slope=-dg*sq(W.v)-Vr/h.v;
    } else out.slope=I(-1e10,1e10);
    return out;
}
// Floating inversion is just a preconditioner. Only interval tests authorize
// a discard or inclusion. A failed inverse leaves the box for subdivision.
bool inverse(const Mat &A,Mat &R){
    double z[N][2*N];
    for(int i=0;i<N;i++)for(int j=0;j<N;j++){
        z[i][j]=A[i][j].mid();z[i][j+N]=(i==j);
    }
    for(int i=0;i<N;i++){
        int p=i;
        for(int j=i+1;j<N;j++)if(std::abs(z[j][i])>std::abs(z[p][i]))p=j;
        if(p!=i)std::swap(z[p],z[i]);
        double f=z[i][i];
        if(!(std::abs(f)>1e-10))return false;
        for(double &a:z[i])a/=f;
        for(int j=0;j<N;j++)if(j!=i){
            double g=z[j][i];
            for(int k=0;k<2*N;k++)z[j][k]-=g*z[i][k];
        }
    }
    for(int i=0;i<N;i++)for(int j=0;j<N;j++){
        R[i][j]=z[i][j+N];
        if(!(R[i][j].mag()<1e7))return false;
    }
    return true;
}
Box midpoint(Box x){for(I &a:x)a=a.mid();return x;}
Box product(const Mat &M,const Box &b){
    Box y{};
    for(int i=0;i<N;i++)for(int j=0;j<N;j++)y[i]=y[i]+M[i][j]*b[j];
    return y;
}
Mat remainder(const Mat &R,const Mat &J){
    Mat D{};
    for(int i=0;i<N;i++)for(int j=0;j<N;j++){
        D[i][j]=(i==j);
        for(int k=0;k<N;k++)D[i][j]=D[i][j]-R[i][k]*J[k][j];
    }
    return D;
}
void printBox(const Box&x){
    for(auto a:x)std::printf(" [%.12g,%.12g]",a.l,a.h);
    std::puts("");
}
Box newton(double r,Box p,Mode mode){
    for(int i=0;i<16;i++){
        Values f=systemAt(r,p,mode,true);
        Mat R;
        if(!inverse(f.jac,R))throw std::runtime_error("seed inverse");
        Box q=product(R,f.f);
        double size=0;
        for(int j=0;j<N;j++){p[j]=p[j].mid()-q[j].mid();size=max(size,q[j].mag());}
        if(size<1e-12)break;
    }
    return p;
}
struct Tube {Box bounds,center; I range,slope;};
bool tube(I r,Box p,Mode mode,Tube &out){
    p=newton(r.mid(),p,mode);
    Mat R;
    if(!inverse(systemAt(r.mid(),p,mode,true).jac,R))return false;
    Box b=product(R,systemAt(r,p,mode,true).f), delta, X;
    for(int j=0;j<N;j++)delta[j]=I(-1,1)*max(1e-12,1.3*b[j].mag());
    for(int k=0;k<14;k++){
        for(int j=0;j<N;j++){
            if(delta[j].mag()>.1)return false;
            X[j]=p[j]+delta[j];
        }
        auto f=systemAt(r,X,mode,true);
        Mat D=remainder(R,f.jac);
        auto d=product(D,delta);
        bool ok=true;
        for(int j=0;j<N;j++){
            I Y=d[j]-b[j];
            if(!Y.inside(delta[j])){
                delta[j]=I(-1,1)*(1.2*Y.mag());ok=false;
            }
        }
        if(!ok)continue;
        if(f.T.l<=1 || (mode==Slide && f.S.l<=1) || X[4].l<=0)return false;
        if(mode==Rim && X[3].zero())return false;
        out={X,p,f.U,f.slope};return true;
    }
    return false;
}

constexpr double left=-.334, right=.739;
constexpr double bothLow=.558, bothHigh=.567, rimLow=.640, rimHigh=.644;
Box seed(Mode m) {
    if(m==Slide)return {.9,1.5,.9,-1.5,.35};
    return {1.202,1.456,2.102,-.965,.19};
}
struct Cell {I r; Tube t;};
struct Branch {
    Mode mode;
    std::vector<Cell> cells;
    bool build(I r,Box p){
        Tube t;
        if(tube(r,p,mode,t)){
            if(!cells.empty()){
                // The next two roots share an endpoint. Check Jacobian
                // injectivity on their hull to join the two enclosures.
                Box h;
                for(int j=0;j<N;j++)h[j]=hull(t.bounds[j],cells.back().t.bounds[j]);
                if(!unique(r.l,h))return false;
            }
            Tube endpoint;
            if(!tube(r.l,t.center,mode,endpoint) || t.slope.l<=0)return false;
            Box h;
            for(int j=0;j<N;j++)h[j]=hull(t.bounds[j],endpoint.bounds[j]);
            if(!unique(r.l,h))return false;
            t.range.l=endpoint.range.l;
            cells.push_back({r,t});return true;
        }
        if(r.width()<1e-12)return false;
        if(!build({r.l,r.mid()},p))return false;
        return build({r.mid(),r.h},cells.back().t.center);
    }
    bool unique(I r,const Box &x)const{
        auto f=systemAt(r,x,mode,true);
        Mat R;
        if(!inverse(f.jac,R))return false;
        auto D=remainder(R,f.jac);
        // A weighted infinity norm via a positive supersolution.
        Box b{1,1,1,1,1};
        for(int iter=0;iter<10;iter++){
            bool strict=true;Box y{};
            for(int i=0;i<N;i++){
                for(int j=0;j<N;j++)y[i]=y[i]+D[i][j].mag()*b[j];
                if(y[i].h>=b[i].l)strict=false;
            }
            if(strict)return true;
            for(int i=0;i<N;i++)b[i]=1+y[i].h;
        }
        return false;
    }
    int index(double r)const{
        auto it=std::lower_bound(cells.begin(),cells.end(),r,[](const Cell &a,double b){return a.r.h<b;});
        if(it==cells.end() || it->r.l>r)throw std::runtime_error("missing branch cell");
        return int(it-cells.begin());
    }
    Tube get(I r)const{
        int a=index(r.l), b=index(r.h);
        Tube t=cells[a].t;
        for(int i=a+1;i<=b;i++){
            const auto &s=cells[i].t;
            for(int j=0;j<N;j++)t.bounds[j]=hull(t.bounds[j],s.bounds[j]);
            t.range=hull(t.range,s.range);t.slope=hull(t.slope,s.slope);
        }
        return t;
    }
};
Branch sym{Slide,{}},mix{Rim,{}};
void build(){
    if(!sym.build({left,bothHigh},seed(Slide)) || !mix.build({bothLow,rimHigh},seed(Rim)))
        throw std::runtime_error("branch inclusion");
    for(auto b:{&sym,&mix}){
        auto t=b->get({b->cells.front().r.l,b->cells.back().r.h});
        std::printf("mode %d count %zu score [%.9g,%.9g] slope [%.9g,%.9g]\n",b->mode,b->cells.size(),t.range.l,t.range.h,t.slope.l,t.slope.h);
        printBox(t.bounds);
    }
}

I disk(I r){
    return (1+r+2*root(2)*r)/(1-r);
}
// Every node uses a certified lower bound on B^2. The upper endpoint
// r=.739 just pads the exact light threshold. Only test the disk witness
// where the theorem's fit condition is in force.
I reference(double r){
    double z=r>0?disk(r).l:0;
    for(const Branch *b:{&sym,&mix})if(b->cells.front().r.l<=r && r<=b->cells.back().r.h){
        const auto &c=b->cells[b->index(r)];
        z=max(z,(c.t.range.l+(I(r)-c.r.l)*c.t.slope).l);
    }
    return z;
}
bool constrain(I &x,I a,I b){
    return a.zero() ? (x*a-b).zero() : x.cut(b/a);
}
struct Cover {
    Mode mode;
    bool boundary;
    unsigned long long nodes=0,local=0,miss=0,refines=0;
    int maxDepth=0;
    double floor2;
    // Optional preorder witness. Only completed trees get a newline. A
    // consumer must check both topology and arithmetic before trusting a leaf.
    std::ostream *trace=nullptr;
    void record(char code) const { if(trace)trace->put(code); }
    // Projection and residual tests plus common multiplier h.
    bool possible(I r,Box &b,double lower){
        I x=b[0],w=b[1],y=b[2],v=b[3],W=w+v;
        I &h=b[4];
        I d=1-r,L=1+2*r,a=(1+r)/L,g=2*a*(1-a),P=a*W;
        I u=1-r*x,z=1-r*y;
        I T=sq(u)+sq(w),S=sq(z)+sq(v);
        if(T.h<1 || (mode!=Slide && S.l>1) || (mode!=Inner && S.h<1))return false;
        // |p_i| <= 2 coordinatewise; |A|,|B| <= 1.
        if((w-P).l>2 || (w-P).h< -2 || (v-P).l>2 || (v-P).h< -2)return false;
        I U=sq(x)+sq(y)+sq(w)+sq(v)-g*sq(W);
        if(!U.cut(sq(x)+sq(y)+sq(w-P)+sq(v-P)))return false;
        if(boundary && U.h<lower)return false;
        T.l=max(T.l,1.);
        if(mode==Slide)S.l=max(S.l,1.);
        I i=inv(root(T)),j=mode==Slide?inv(root(S)):I(1);
        I A=x-1+u*i,B=w*(1-i)-P,D=mode==Slide?y-1+z*j:d*y,E=v*(1-j)-P;
        I sum=B+E;
        if(!sum.cut(-W/L-i*w-j*v))return false;
        I V=sq(A)+sq(D)+sq(B)+sq(E);
        if(!V.cut(sq(A)+sq(D)+.5*(sq(sum)+sq(w*(1-i)-v*(1-j)))))return false;
        if(!V.cut({boundary?1.:floor2,1.}))return false;
        if((sq(U)*U-sq(I(lower))*lower*V).h<0)return false;
        if(U.l>0){
            I val=3*V/U;
            if(!boundary){if(!h.cut(val))return false;}
            else if(!h.cut({0,val.h}))return false;
        }
        I Fw=w-g*W,Fv=v-g*W;
        I C=(d*x*w-P*u)*i*i*i;
        I fx=A-r*w*C, fw=B-u*C-a*sum;
        if(!constrain(h,x,fx) || !constrain(h,Fw,fw))return false;
        if(mode==Slide){
            I H=(d*y*v-P*z)*j*j*j;
            I fy=D-r*v*H,fv=E-z*H-a*sum;
            if(!constrain(h,y,fy) || !constrain(h,Fv,fv))return false;
            if(boundary && x.width()<.2 && w.width()<.2 && v.width()<.2 && y.width()<.2){
                // Center h*(U-lower)-(V-1) at fixed h. Its trial gradient
                // vanishes at a stationary point. Include variation in r.
                I X=x.mid(),Y=y.mid(),Q=w.mid(),Z=v.mid(),R=r.l;
                I M=Q+Z,al=(1+R)/(1+2*R),P0=al*M;
                I u0=1-R*X,z0=1-R*Y;
                I I0=inv(root(sq(u0)+sq(Q))),I1=inv(root(sq(z0)+sq(Z)));
                I U0=sq(X)+sq(Y)+sq(Q)+sq(Z)-2*al*(1-al)*sq(M);
                I V0=sq(X-1+u0*I0)+sq(Y-1+z0*I1)+sq(Q*(1-I0)-P0)+sq(Z*(1-I1)-P0);
                I da=-inv(sq(L));
                I dr=2*(x*w*C+y*v*H+da*W*sum-h*da*(1-2*a)*sq(W));
                I slope=(h*x-fx)*(x-X)+(h*y-fy)*(y-Y)+(h*Fw-fw)*(w-Q)+(h*Fv-fv)*(v-Z);
                if((h*(U0-lower)-(V0-1)+2*slope+dr*(r-R)).h<0)return false;
            }
        }else if(mode==Inner){
            // A strictly interior shifted argument has y != 0.
            if(!h.cut(sq(d)) || !constrain(h,Fv,-a*sum))return false;
        }else{
            if(!constrain(h,v*y+r*z*Fv,v*sq(d)*y-r*z*a*sum))return false;
        }
        return true;
    }
    bool covered(I r,Box b){
        if(!boundary || mode==Inner)return false;
        const Branch &branch=mode==Slide?sym:mix;
        if(r.l<branch.cells.front().r.l || r.h>branch.cells.back().r.h)return false;
        Tube t=branch.get(r);
        for(int j=0;j<N;j++){
            b[j]=hull(b[j],t.bounds[j]);
            if(b[j].width()>.22)return false;
        }
        if(!branch.unique(r,b))return false;
        local++;return true;
    }
    // Necessary centered mean-value equations. Rows of a preconditioned
    // Jacobian give interval Gauss-Seidel cuts on the displacement.
    bool refine(I r,Box &b){
        auto f=systemAt(r,b,mode,boundary);
        for(I y:f.f)if(!y.zero())return false;
        Mat R;
        if(!inverse(f.jac,R))return true;
        auto p=midpoint(b);
        auto C=product(R,systemAt(r,p,mode,boundary).f);
        Mat D=remainder(R,f.jac);
        Box delta;
        for(int i=0;i<N;i++)delta[i]=b[i]-p[i];
        for(int k=0;k<2;k++)for(int i=0;i<N;i++){
            I s=-C[i];
            for(int j=0;j<N;j++)if(i!=j)s=s+D[i][j]*delta[j];
            if(!constrain(delta[i],1-D[i][i],s))return false;
        }
        for(int i=0;i<N;i++)if(!b[i].cut(p[i]+delta[i]))return false;
        return true;
    }
    void visit(I r,Box b,int depth){
        nodes++;maxDepth=max(maxDepth,depth);
        if(mode==Slide && b[0].l>b[2].h){record('o');return;}
        double lower=reference(r.l).l;
        if(!possible(r,b,lower)){record('p');return;}
        bool refined=false;
        double diam=0;
        for(int i=0;i<4;i++)diam=max(diam,b[i].width());
        if(diam<.05 && r.width()<.006){
            if(covered(r,b)){record('u');return;}
            refines++;
            refined=true;
            if(!refine(r,b)){record('r');return;}
            if(!possible(r,b,lower)){record('q');return;}
            if(covered(r,b)){record('v');return;}
        }
        int j=N;
        double size=6*r.width();
        for(int i=0;i<N;i++){
            double s=b[i].width()*(i==4?3.:1.);
            if(s>size){size=s;j=i;}
        }
        if(depth>150 || size<1.e-6){
            if(++miss<=3){
                std::printf("unresolved r=[%.12g,%.12g] mode=%d boundary=%d",r.l,r.h,mode,boundary);
                printBox(b);std::fflush(stdout);
            }
            if(miss>3)throw std::runtime_error("unresolved");
            return;
        }
        record(static_cast<char>((refined?'A':'0')+j));
        if(j==N){
            visit({r.l,r.mid()},b,depth+1);
            visit({r.mid(),r.h},b,depth+1);
        }else{
            I a=b[j];b[j].h=a.mid();visit(r,b,depth+1);
            b[j]={a.mid(),a.h};visit(r,b,depth+1);
        }
    }
    bool run(I r){
        Box b{I(-1,3),I(0,5),I(-1,3),I(-5,5),I(0,1)};
        visit(r,b,0);
        if(!miss)record('\n');
        std::printf("r=[%.10g,%.10g] mode=%d boundary=%d nodes=%llu refinements=%llu unique=%llu unresolved=%llu depth=%d\n",
                    r.l,r.h,mode,boundary,nodes,refines,local,miss,maxDepth);
        std::fflush(stdout);return miss==0;
    }
};

void require(bool ok,const char *label){
    if(!ok)throw std::runtime_error(label);
}
Tube linked(const Branch &b,I r){
    auto t=b.get(r);
    Tube p;
    require(tube(r,t.center,b.mode,p),"endpoint enclosure");
    for(int j=0;j<N;j++)t.bounds[j]=hull(t.bounds[j],p.bounds[j]);
    require(b.unique(r,t.bounds),"endpoint identity");
    return p;
}
void transition(Mode m,double r,int sign){
    Tube v=linked(mix,r);
    I diff=v.range-(m==Slide?linked(sym,r).range:disk(r));
    require((sign*diff).l>0,"crossing sign");
    std::printf("r=%.17g mixed minus %s [%.14g,%.14g]\n",r,
                m==Slide?"symmetric":"disk",diff.l,diff.h);
}
void checkBranches(){
    for(const Branch *b:{&sym,&mix})for(auto &cell:b->cells){
        const auto &t=cell.t;
        require(t.range.l>4 && t.slope.l>0,"monotone lower bound");
        if(cell.r.l<=rimLow){
            I r=cell.r;
            if(r.l<0)r=hull(r,-r);
            require(t.range.l>disk(r).h,"disk excluded");
        }
        if(b->mode==Slide){
            Box z=t.bounds;
            Box flip={z[2],-z[3],z[0],-z[1],z[4]};
            for(int j=0;j<N;j++)z[j]=hull(z[j],flip[j]);
            require(b->unique(cell.r,z),"symmetric identity");
            require(z[1].l>1.3,"physical stationary scale");
        }else{
            require(t.bounds[1].l>0 && t.bounds[3].h<0,"mixed signs");
            require(b->unique(cell.r,t.bounds),"mixed box uniqueness");
        }
    }
    const I overlap(bothLow,bothHigh),rim(rimLow,rimHigh);
    require(sym.get(overlap).slope.h<mix.get(overlap).slope.l,"first slope separation");
    require(mix.get(rim).slope.h<((2+2*root(2))/sq(1-rim)).l,"second slope separation");
    transition(Slide,.5622679132,-1);
    transition(Slide,.56226791323,1);
    transition(Rim,.6427753186,1);
    transition(Rim,.64277531863,-1);
    auto two=linked(mix,I(3)/5);
    require(root(two.range).inside({2.96962076111,2.96962076113}),"two sevenths");
    std::printf("2/7 coefficient [%.17g,%.17g]\n",root(two.range).l,root(two.range).h);
}
// Print exact dyadic endpoints, all of magnitude >= 1/8.
void exportBoxes(const char *file){
    std::ofstream out(file,std::ios::binary);
    out.exceptions(std::ios::badbit|std::ios::failbit);
    out<<"r0\tr1\tx0\tx1\tw0\tw1\ty0\ty1\tv0\tv1\th0\th1\n";
    out<<std::fixed<<std::setprecision(60);
    for(auto &c:mix.cells){
        out<<c.r.l<<'\t'<<c.r.h;
        for(auto x:c.t.bounds){
            require(x.l>=.125 || x.h<=-.125,"export range");
            out<<'\t'<<x.l<<'\t'<<x.h;
        }
        out<<'\n';
    }
    out.close();
}

int main(int argc,char **argv){
    try{
        require(std::fegetround()==FE_TONEAREST && up(0.)*2>up(0.) &&
                up(-1.)>-1. && dn(-1.)< -1. && up(1.)>1. && dn(1.)<1.,
                "unsupported floating-point environment");
        std::feclearexcept(FE_ALL_EXCEPT);
        build();
        checkBranches();
        if(argc==3 && std::string(argv[1])=="--boxes"){exportBoxes(argv[2]);return 0;}
        if(argc==2 && std::string(argv[1])=="--branches")return 0;
        std::ofstream trace;
        if(argc==3 && std::string(argv[1])=="--trace"){
            if(std::filesystem::exists(argv[2]))throw std::runtime_error("trace already exists");
            trace.exceptions(std::ios::badbit|std::ios::failbit);
            trace.open(argv[2],std::ios::binary);
            trace<<"CC1\n";
        }else if(argc!=1)throw std::runtime_error("use --boxes FILE, --trace FILE, --branches or no arguments");
        for(int k=0;k<3;k++)for(int e=1;e>=0;e--){
            Cover c{Mode(k),e==1};c.floor2=.19;
            if(trace.is_open())c.trace=&trace;
            if(k==0 && e==1){
                const double points[]={left,.1,bothLow,.563,.569,.58,.6,rimHigh,right};
                for(int j=1;j<9;j++){
                    Cover piece=c;
                    require(piece.run({points[j-1],points[j]}),"slide cover");
                }
            }else require(c.run({left,right}),"cover");
        }
        require(!std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW),"exceptional arithmetic");
        if(trace.is_open()){trace<<"END\n";trace.close();}
        std::puts("All six cases passed. Use with the separate small-residual certificate.");
        return 0;
    } catch(const std::exception &e){std::fprintf(stderr,"%s\n",e.what());return 1;}
}
