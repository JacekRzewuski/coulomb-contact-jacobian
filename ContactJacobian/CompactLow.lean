import ContactJacobian.CompactDouble

/-! Exact exclusion of the low-radius symmetric stationary alternatives. -/
noncomputable section
namespace ContactElim.Compact
open Directions
set_option maxHeartbeats 1500000

private def upperCertificate (z uvar : ℝ) :=
  (1171052009239479343/70312500000000000:ℝ)*(1-z)^5*(1-uvar)^7+
  (264318844339103835827/1898437500000000000:ℝ)*(1-z)^5*uvar^1*(1-uvar)^6+
  (937777244840914707481/1898437500000000000:ℝ)*(1-z)^5*uvar^2*(1-uvar)^5+
  (122064318167234078609/126562500000000000:ℝ)*(1-z)^5*uvar^3*(1-uvar)^4+
  (141642385824514078609/126562500000000000:ℝ)*(1-z)^5*uvar^4*(1-uvar)^3+
  (1464855479721826707481/1898437500000000000:ℝ)*(1-z)^5*uvar^5*(1-uvar)^2+
  (20568372838812675401/70312500000000000:ℝ)*(1-z)^5*uvar^6*(1-uvar)^1+
  (89238069798277462261/1898437500000000000:ℝ)*(1-z)^5*uvar^7+
  (615319035837925423/14062500000000000:ℝ)*z^1*(1-z)^4*(1-uvar)^7+
  (48525526549702597009/126562500000000000:ℝ)*z^1*(1-z)^4*uvar^1*(1-uvar)^6+
  (19881376550485514203/14062500000000000:ℝ)*z^1*(1-z)^4*uvar^2*(1-uvar)^5+
  (72155990448087518609/25312500000000000:ℝ)*z^1*(1-z)^4*uvar^3*(1-uvar)^4+
  (86035088167116478609/25312500000000000:ℝ)*z^1*(1-z)^4*uvar^4*(1-uvar)^3+
  (303508533732304235827/126562500000000000:ℝ)*z^1*(1-z)^4*uvar^5*(1-uvar)^2+
  (39110269041718026203/42187500000000000:ℝ)*z^1*(1-z)^4*uvar^6*(1-uvar)^1+
  (19162322631709154087/126562500000000000:ℝ)*z^1*(1-z)^4*uvar^7+
  (985437292744841963/35156250000000000:ℝ)*z^2*(1-z)^3*(1-uvar)^7+
  (6017081127625919579/21093750000000000:ℝ)*z^2*(1-z)^3*uvar^1*(1-uvar)^6+
  (24619573111027548689/21093750000000000:ℝ)*z^2*(1-z)^3*uvar^2*(1-uvar)^5+
  (10720676182360235803/4218750000000000:ℝ)*z^2*(1-z)^3*uvar^3*(1-uvar)^4+
  (4519335778080327401/1406250000000000:ℝ)*z^2*(1-z)^3*uvar^4*(1-uvar)^3+
  (16694577780382686203/7031250000000000:ℝ)*z^2*(1-z)^3*uvar^5*(1-uvar)^2+
  (20074458912386876203/21093750000000000:ℝ)*z^2*(1-z)^3*uvar^6*(1-uvar)^1+
  (3371050846508343029/21093750000000000:ℝ)*z^2*(1-z)^3*uvar^7+
  (204995106981811259/35156250000000000:ℝ)*z^3*(1-z)^2*(1-uvar)^7+
  (65900048909358553/781250000000000:ℝ)*z^3*(1-z)^2*uvar^1*(1-uvar)^6+
  (319094487079408587/781250000000000:ℝ)*z^3*(1-z)^2*uvar^2*(1-uvar)^5+
  (1382587936737645101/1406250000000000:ℝ)*z^3*(1-z)^2*uvar^3*(1-uvar)^4+
  (1868487992892507901/1406250000000000:ℝ)*z^3*(1-z)^2*uvar^4*(1-uvar)^3+
  (2408790393179154151/2343750000000000:ℝ)*z^3*(1-z)^2*uvar^5*(1-uvar)^2+
  (2988744853679775401/7031250000000000:ℝ)*z^3*(1-z)^2*uvar^6*(1-uvar)^1+
  (511583299369208093/7031250000000000:ℝ)*z^3*(1-z)^2*uvar^7+
  (9800905810182857/23437500000000000:ℝ)*z^4*(1-z)^1*(1-uvar)^7+
  (274052189297655367/23437500000000000:ℝ)*z^4*(1-z)^1*uvar^1*(1-uvar)^6+
  (1556869790334973261/23437500000000000:ℝ)*z^4*(1-z)^1*uvar^2*(1-uvar)^5+
  (160871176672198763/937500000000000:ℝ)*z^4*(1-z)^1*uvar^3*(1-uvar)^4+
  (225410102603936867/937500000000000:ℝ)*z^4*(1-z)^1*uvar^4*(1-uvar)^3+
  (295350245960727717/1562500000000000:ℝ)*z^4*(1-z)^1*uvar^5*(1-uvar)^2+
  (366369334069825967/4687500000000000:ℝ)*z^4*(1-z)^1*uvar^6*(1-uvar)^1+
  (61519177302743531/4687500000000000:ℝ)*z^4*(1-z)^1*uvar^7+
  (43273669640073/7812500000000000:ℝ)*z^5*(1-uvar)^7+
  (105408438550739/244140625000000:ℝ)*z^5*uvar^1*(1-uvar)^6+
  (10372728050849547/3906250000000000:ℝ)*z^5*uvar^2*(1-uvar)^5+
  (21534205423255053/3125000000000000:ℝ)*z^5*uvar^3*(1-uvar)^4+
  (14550951656988599/1562500000000000:ℝ)*z^5*uvar^4*(1-uvar)^3+
  (52564341225083717/7812500000000000:ℝ)*z^5*uvar^5*(1-uvar)^2+
  (9160958886306307/3906250000000000:ℝ)*z^5*uvar^6*(1-uvar)^1+
  (4169591167204229/15625000000000000:ℝ)*z^5*uvar^7

set_option maxHeartbeats 1500000 in
private theorem low_upper {r t : ℝ}
    (hl : (-1/3:ℝ) ≤ r) (hr : r ≤ (57/100:ℝ))
    (tl : (27/25:ℝ) ≤ t) (th : t ≤ (13/10:ℝ)) : Symmetric.Q r t < 0 := by
  let z := (r-(-1/3:ℝ))/(271/300:ℝ)
  let uvar := (t-(27/25:ℝ))/(11/50:ℝ)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have ul : 0 ≤ uvar := by dsimp [uvar]; linarith
  have uh : 0 ≤ 1-uvar := by dsimp [uvar]; linarith
  have nn : 0 ≤ upperCertificate z uvar := by unfold upperCertificate; positivity
  have identity : -Symmetric.Q r t = (43273669640073/7812500000000000:ℝ)+upperCertificate z uvar := by
    dsimp [z,uvar,upperCertificate,Symmetric.Q,Symmetric.alpha,Symmetric.beta]
    ring
  linarith

private def lowerCertificate (z uvar : ℝ) :=
  (7177372/759375:ℝ)*(1-z)^5*(1-uvar)^7+
  (18286868/253125:ℝ)*(1-z)^5*uvar^1*(1-uvar)^6+
  (179220892/759375:ℝ)*(1-z)^5*uvar^2*(1-uvar)^5+
  (540724804/1265625:ℝ)*(1-z)^5*uvar^3*(1-uvar)^4+
  (4882350532/10546875:ℝ)*(1-z)^5*uvar^4*(1-uvar)^3+
  (712508006756/2373046875:ℝ)*(1-z)^5*uvar^5*(1-uvar)^2+
  (6404256739972/59326171875:ℝ)*(1-z)^5*uvar^6*(1-uvar)^1+
  (911743337708/54931640625:ℝ)*(1-z)^5*uvar^7+
  (521708/16875:ℝ)*z^1*(1-z)^4*(1-uvar)^7+
  (1353412/5625:ℝ)*z^1*(1-z)^4*uvar^1*(1-uvar)^6+
  (202190932/253125:ℝ)*z^1*(1-z)^4*uvar^2*(1-uvar)^5+
  (9283741492/6328125:ℝ)*z^1*(1-z)^4*uvar^3*(1-uvar)^4+
  (254784975452/158203125:ℝ)*z^1*(1-z)^4*uvar^4*(1-uvar)^3+
  (4180677127196/3955078125:ℝ)*z^1*(1-z)^4*uvar^5*(1-uvar)^2+
  (12662063194388/32958984375:ℝ)*z^1*(1-z)^4*uvar^6*(1-uvar)^1+
  (16385223509564/274658203125:ℝ)*z^1*(1-z)^4*uvar^7+
  (591416/16875:ℝ)*z^2*(1-z)^3*(1-uvar)^7+
  (4762232/16875:ℝ)*z^2*(1-z)^3*uvar^1*(1-uvar)^6+
  (135628072/140625:ℝ)*z^2*(1-z)^3*uvar^2*(1-uvar)^5+
  (3831171544/2109375:ℝ)*z^2*(1-z)^3*uvar^3*(1-uvar)^4+
  (537313744808/263671875:ℝ)*z^2*(1-z)^3*uvar^4*(1-uvar)^3+
  (998604406888/732421875:ℝ)*z^2*(1-z)^3*uvar^5*(1-uvar)^2+
  (27687418292728/54931640625:ℝ)*z^2*(1-z)^3*uvar^6*(1-uvar)^1+
  (109129986788408/1373291015625:ℝ)*z^2*(1-z)^3*uvar^7+
  (10568/625:ℝ)*z^3*(1-z)^2*(1-uvar)^7+
  (4092392/28125:ℝ)*z^3*(1-z)^2*uvar^1*(1-uvar)^6+
  (368219752/703125:ℝ)*z^3*(1-z)^2*uvar^2*(1-uvar)^5+
  (3614032648/3515625:ℝ)*z^3*(1-z)^2*uvar^3*(1-uvar)^4+
  (524426881528/439453125:ℝ)*z^3*(1-z)^2*uvar^4*(1-uvar)^3+
  (1805079784472/2197265625:ℝ)*z^3*(1-z)^2*uvar^5*(1-uvar)^2+
  (17091018825304/54931640625:ℝ)*z^3*(1-z)^2*uvar^6*(1-uvar)^1+
  (68779180705304/1373291015625:ℝ)*z^3*(1-z)^2*uvar^7+
  (5788/1875:ℝ)*z^4*(1-z)^1*(1-uvar)^7+
  (1467868/46875:ℝ)*z^4*(1-z)^1*uvar^1*(1-uvar)^6+
  (146780636/1171875:ℝ)*z^4*(1-z)^1*uvar^2*(1-uvar)^5+
  (7755832124/29296875:ℝ)*z^4*(1-z)^1*uvar^3*(1-uvar)^4+
  (79256432316/244140625:ℝ)*z^4*(1-z)^1*uvar^4*(1-uvar)^3+
  (1422986579004/6103515625:ℝ)*z^4*(1-z)^1*uvar^5*(1-uvar)^2+
  (1672214893172/18310546875:ℝ)*z^4*(1-z)^1*uvar^6*(1-uvar)^1+
  (6916935087188/457763671875:ℝ)*z^4*(1-z)^1*uvar^7+
  (196/3125:ℝ)*z^5*(1-uvar)^7+
  (139844/78125:ℝ)*z^5*uvar^1*(1-uvar)^6+
  (19033604/1953125:ℝ)*z^5*uvar^2*(1-uvar)^5+
  (1176457828/48828125:ℝ)*z^5*uvar^3*(1-uvar)^4+
  (7940894716/244140625:ℝ)*z^5*uvar^4*(1-uvar)^3+
  (152180630204/6103515625:ℝ)*z^5*uvar^5*(1-uvar)^2+
  (12499012108/1220703125:ℝ)*z^5*uvar^6*(1-uvar)^1+
  (267926982172/152587890625:ℝ)*z^5*uvar^7

set_option maxHeartbeats 1500000 in
private theorem low_lower {r t : ℝ}
    (hl : (-1/3:ℝ) ≤ r) (hr : r ≤ (1/5:ℝ))
    (tl : (1:ℝ) ≤ t) (th : t ≤ (27/25:ℝ)) : Symmetric.Q r t < 0 := by
  let z := (r-(-1/3:ℝ))/(8/15:ℝ)
  let uvar := (t-(1:ℝ))/(2/25:ℝ)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have ul : 0 ≤ uvar := by dsimp [uvar]; linarith
  have uh : 0 ≤ 1-uvar := by dsimp [uvar]; linarith
  have nn : 0 ≤ lowerCertificate z uvar := by unfold lowerCertificate; positivity
  have identity : -Symmetric.Q r t = (196/3125:ℝ)+lowerCertificate z uvar := by
    dsimp [z,uvar,lowerCertificate,Symmetric.Q,Symmetric.alpha,Symmetric.beta]
    ring
  linarith

private def leftCertificate (z uvar : ℝ) :=
  (113349187193/312500000000:ℝ)*(1-z)^4*(1-uvar)^4+
  (95321187193/78125000000:ℝ)*(1-z)^4*uvar^1*(1-uvar)^3+
  (223444361579/156250000000:ℝ)*(1-z)^4*uvar^2*(1-uvar)^2+
  (50466723193/78125000000:ℝ)*(1-z)^4*uvar^3*(1-uvar)^1+
  (22876867193/312500000000:ℝ)*(1-z)^4*uvar^4+
  (118575437193/78125000000:ℝ)*z^1*(1-z)^3*(1-uvar)^4+
  (105671012193/19531250000:ℝ)*z^1*(1-z)^3*uvar^1*(1-uvar)^3+
  (270881321579/39062500000:ℝ)*z^1*(1-z)^3*uvar^2*(1-uvar)^2+
  (72080517393/19531250000:ℝ)*z^1*(1-z)^3*uvar^3*(1-uvar)^1+
  (50625490793/78125000000:ℝ)*z^1*(1-z)^3*uvar^4+
  (301586061579/156250000000:ℝ)*z^2*(1-z)^2*(1-uvar)^4+
  (274396621579/39062500000:ℝ)*z^2*(1-z)^2*uvar^1*(1-uvar)^3+
  (722728636737/78125000000:ℝ)*z^2*(1-z)^2*uvar^2*(1-uvar)^2+
  (200055329419/39062500000:ℝ)*z^2*(1-z)^2*uvar^3*(1-uvar)^1+
  (150618025419/156250000000:ℝ)*z^2*(1-z)^2*uvar^4+
  (69972699693/78125000000:ℝ)*z^3*(1-z)^1*(1-uvar)^4+
  (31661453659/9765625000:ℝ)*z^3*(1-z)^1*uvar^1*(1-uvar)^3+
  (164865512029/39062500000:ℝ)*z^3*(1-z)^1*uvar^2*(1-uvar)^2+
  (2782921327/1220703125:ℝ)*z^3*(1-z)^1*uvar^3*(1-uvar)^1+
  (31639204529/78125000000:ℝ)*z^3*(1-z)^1*uvar^4+
  (40013938443/312500000000:ℝ)*z^4*(1-uvar)^4+
  (17172255509/39062500000:ℝ)*z^4*uvar^1*(1-uvar)^3+
  (81957175579/156250000000:ℝ)*z^4*uvar^2*(1-uvar)^2+
  (2327004993/9765625000:ℝ)*z^4*uvar^3*(1-uvar)^1+
  (7850812807/312500000000:ℝ)*z^4*uvar^4

set_option maxHeartbeats 1500000 in
private theorem low_left {r t : ℝ}
    (hl : (1/5:ℝ) ≤ r) (hr : r ≤ (57/100:ℝ))
    (tl : (1:ℝ) ≤ t) (th : t ≤ (27/25:ℝ)) : Symmetric.alpha r t*(-2/5)+Symmetric.beta r t < 0 := by
  let z := (r-(1/5:ℝ))/(37/100:ℝ)
  let uvar := (t-(1:ℝ))/(2/25:ℝ)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have ul : 0 ≤ uvar := by dsimp [uvar]; linarith
  have uh : 0 ≤ 1-uvar := by dsimp [uvar]; linarith
  have nn : 0 ≤ leftCertificate z uvar := by unfold leftCertificate; positivity
  have identity : -(Symmetric.alpha r t*(-2/5)+Symmetric.beta r t) = (7850812807/312500000000:ℝ)+leftCertificate z uvar := by
    dsimp [z,uvar,leftCertificate,Symmetric.Q,Symmetric.alpha,Symmetric.beta]
    ring
  linarith

private def rightCertificate (z uvar : ℝ) :=
  (656317303/200000000:ℝ)*(1-z)^4*(1-uvar)^4+
  (723811703/50000000:ℝ)*(1-z)^4*uvar^1*(1-uvar)^3+
  (2378546789/100000000:ℝ)*(1-z)^4*uvar^2*(1-uvar)^2+
  (4316985171/250000000:ℝ)*(1-z)^4*uvar^3*(1-uvar)^1+
  (23385011871/5000000000:ℝ)*(1-z)^4*uvar^4+
  (385921303/50000000:ℝ)*z^1*(1-z)^3*(1-uvar)^4+
  (433225543/12500000:ℝ)*z^1*(1-z)^3*uvar^1*(1-uvar)^3+
  (57812909/1000000:ℝ)*z^1*(1-z)^3*uvar^2*(1-uvar)^2+
  (13288580431/312500000:ℝ)*z^1*(1-z)^3*uvar^3*(1-uvar)^1+
  (72810132219/6250000000:ℝ)*z^1*(1-z)^3*uvar^4+
  (588615109/100000000:ℝ)*z^2*(1-z)^2*(1-uvar)^4+
  (679113221/25000000:ℝ)*z^2*(1-z)^2*uvar^1*(1-uvar)^3+
  (11585955531/250000000:ℝ)*z^2*(1-z)^2*uvar^2*(1-uvar)^2+
  (108551374961/3125000000:ℝ)*z^2*(1-z)^2*uvar^3*(1-uvar)^1+
  (604378648437/62500000000:ℝ)*z^2*(1-z)^2*uvar^4+
  (78557493/50000000:ℝ)*z^3*(1-z)^1*(1-uvar)^4+
  (238340741/31250000:ℝ)*z^3*(1-z)^1*uvar^1*(1-uvar)^3+
  (8456105533/625000000:ℝ)*z^3*(1-z)^1*uvar^2*(1-uvar)^2+
  (20433738127/1953125000:ℝ)*z^3*(1-z)^1*uvar^3*(1-uvar)^1+
  (93354574889/31250000000:ℝ)*z^3*(1-z)^1*uvar^4+
  (13122697/200000000:ℝ)*z^4*(1-uvar)^4+
  (126809679/312500000:ℝ)*z^4*uvar^1*(1-uvar)^3+
  (2088892453/2500000000:ℝ)*z^4*uvar^2*(1-uvar)^2+
  (11183897361/15625000000:ℝ)*z^4*uvar^3*(1-uvar)^1+
  (27523501637/125000000000:ℝ)*z^4*uvar^4

set_option maxHeartbeats 1500000 in
private theorem low_right {r t : ℝ}
    (hl : (1/5:ℝ) ≤ r) (hr : r ≤ (57/100:ℝ))
    (tl : (1:ℝ) ≤ t) (th : t ≤ (27/25:ℝ)) : Symmetric.alpha r t*3+Symmetric.beta r t < 0 := by
  let z := (r-(1/5:ℝ))/(37/100:ℝ)
  let uvar := (t-(1:ℝ))/(2/25:ℝ)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have ul : 0 ≤ uvar := by dsimp [uvar]; linarith
  have uh : 0 ≤ 1-uvar := by dsimp [uvar]; linarith
  have nn : 0 ≤ rightCertificate z uvar := by unfold rightCertificate; positivity
  have identity : -(Symmetric.alpha r t*3+Symmetric.beta r t) = (13122697/200000000:ℝ)+rightCertificate z uvar := by
    dsimp [z,uvar,rightCertificate,Symmetric.Q,Symmetric.alpha,Symmetric.beta]
    ring
  linarith

/-- The two elimination equations have no physically admissible root in
the low-radius interval. All sign exclusions are exact rational certificates. -/
theorem symmetric_low_excluded {r t x : ℝ}
    (rl : -1/3 ≤ r) (rh : r ≤ 57/100) (tl : 1 < t) (th : t ≤ 13/10)
    (hq : Symmetric.Q r t = 0) (hx : Symmetric.alpha r t*x+Symmetric.beta r t = 0)
    (geometry : (1-r*x)^2 ≤ t^2) (xh : x ≤ 3) : False := by
  by_cases upper : 27/25 ≤ t
  · have negative := low_upper rl rh upper th
    linarith
  have top : t ≤ 27/25 := (lt_of_not_ge upper).le
  by_cases lower : r ≤ 1/5
  · have negative := low_lower rl lower tl.le top
    linarith
  have bottom : 1/5 ≤ r := (lt_of_not_ge lower).le
  have first_le : 1-r*x ≤ t := by nlinarith
  have xl : -2/5 ≤ x := by
    by_contra! small
    have product := mul_nonneg (show 0 ≤ r-1/5 by linarith) (show 0 ≤ -x by linarith)
    nlinarith
  have left := low_left bottom rh tl.le top
  have right := low_right bottom rh tl.le top
  by_cases sign : 0 ≤ Symmetric.alpha r t
  · have bounded := mul_le_mul_of_nonneg_left xh sign
    linarith
  · have bounded := mul_le_mul_of_nonpos_left xl (le_of_not_ge sign)
    linarith

/-- Every nonaxial symmetric active candidate satisfies the selected radius
guard; no numerical root counter or floating-point cover is used. -/
theorem symmetric_candidate_radius {m r h : ℝ} {p : E} (hm : 0 < m)
    (large : mixedEnd ≤ m) (hr : r = param m) (candidate : Candidate r .slide p h)
    (same : p 0 = p 2) (opposite : p 1 = -p 3) (active : rawV r p = 1)
    (nonzero : p 1 ≠ 0) : 13/10 < Real.sqrt (first r p^2+p 1^2) := by
  by_contra! low
  obtain ⟨eq,linear⟩ := symmetric_candidate_equations hm large hr candidate same opposite active nonzero
  obtain ⟨rl,rh⟩ := symmetric_domain hm large
  rw [← hr] at rl rh
  have geometry : (1-r*p 0)^2 ≤ Real.sqrt (first r p^2+p 1^2)^2 := by
    rw [Real.sq_sqrt (by positivity)]
    unfold first
    nlinarith [sq_nonneg (p 1)]
  exact symmetric_low_excluded rl rh candidate.1.1 low eq linear geometry candidate.2.2.2.1.2.1

/-- All symmetric active double-sliding candidates satisfy comparison with
the selected symmetric score, including axial trials and every radius. -/
theorem symmetric_full_comparison {m r h z : ℝ} {p : E}
    (hm : 0 < m) (large : mixedEnd ≤ m) (hr : r = param m)
    (candidate : Candidate r .slide p h) (same : p 0 = p 2) (opposite : p 1 = -p 3)
    (active : rawV r p = 1) (selected : SymmetricScore m z) :
    U r p^3 ≤ z^3*rawV r p := by
  by_cases zero : p 1 = 0
  · exact symmetric_axial_comparison hm large hr candidate same opposite active zero selected
  · have big := symmetric_candidate_radius hm large hr candidate same opposite active zero
    exact symmetric_candidate_comparison hm large hr candidate same opposite active big zero selected

end ContactElim.Compact
