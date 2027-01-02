import ContactJacobian.CompactChord

/-! The same polynomial expressions are used over the reals and the
outward-rounded bands. The fourth coordinate is reflected throughout.
The inverse parameter is supplied separately so this part has no division. -/
namespace ContactElim.Compact.Ray.Chord

structure Four (α : Type) where
  x : α
  y : α
  z : α
  w : α

structure State (α : Type) where
  R : Four α
  P : Four α
  M : Four α

variable {α : Type} [Add α] [Sub α] [Mul α] [OfNat α 0] [OfNat α 1] [OfNat α 2]

def plus (x y : Four α) : Four α := ⟨x.x+y.x,x.y+y.y,x.z+y.z,x.w+y.w⟩
def diff (x y : Four α) : Four α := ⟨x.x-y.x,x.y-y.y,x.z-y.z,x.w-y.w⟩
def scale (a : α) (x : Four α) : Four α := ⟨a*x.x,a*x.y,a*x.z,a*x.w⟩
def dot (x y : Four α) := x.x*y.x+x.y*y.y+x.z*y.z+x.w*y.w

def State.X (s : State α) := plus s.R s.P
def W (g : α) (s : State α) := diff (scale g s.R) s.P

def state (r i a T c n z b : α) : State α :=
  ⟨⟨(1-r-(T-r)*c)*i,((1-a)*T-1)*n+a*b,(1-r)*(1-z)*i,a*(T*n-b)⟩,
   ⟨1-c,n,1-z,b⟩,⟨0-c*i,(1-a)*n,0,a*n⟩⟩

def first (r i a T x y : α) : State α :=
  ⟨⟨0-(T-r)*x*i,((1-a)*T-1)*y,0,a*T*y⟩,
   ⟨0-x,y,0,0⟩,⟨0-x*i,(1-a)*y,0,a*y⟩⟩

def second (r i a x y : α) : State α :=
  ⟨⟨0,a*y,0-(1-r)*x*i,0-a*y⟩,⟨0,0,0-x,y⟩,⟨0,0,0,0⟩⟩

def linear (g : α) (s d : State α) := dot (W g s) d.R-dot s.X d.P

def curvature (g : α) (d e : State α) :=
  g*dot d.R e.R-dot d.P e.R-dot e.P d.R-dot d.P e.P

def slope (g : α) (s t d : State α) := dot (W g s) d.M+dot t.M (W g d)

def loss (s t d : State α) :=
  0-dot (plus s.P t.P) d.R-dot (plus s.X t.X) d.P

def assemble (g : α) (s t d e : State α) (l m : α) : Form α :=
  let a := g*dot t.M t.M
  let p := dot t.M t.P
  let f := slope g s t d
  let j := slope g s t e
  ⟨a*(curvature g d d-l)-f*f,a*(curvature g e e-m)-j*j,
    a*curvature g d e-f*j,a*loss s t d+2*p*f,a*loss s t e+2*p*j,p⟩

def build (r i a T g c n z b C N Z B : α) : Form α :=
  let s := state r i a T c n z b
  let t := state r i a T C N Z B
  let x := 0-(n+N)
  let y := c+C
  let u := 0-(b+B)
  let v := z+Z
  assemble g s t (first r i a T x y) (second r i a u v)
    (linear g s (first r i a T c n)*(x*x+y*y))
    (linear g s (second r i a z b)*(u*u+v*v))

end ContactElim.Compact.Ray.Chord
