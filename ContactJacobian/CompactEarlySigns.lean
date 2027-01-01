import ContactJacobian.CompactEarlyCore

/-! Exact rational signs excluding early nonaxial symmetric stationary roots. -/
noncomputable section
namespace ContactElim.Compact
set_option maxHeartbeats 1500000

private def earlyBelowCertificate (z v : ℝ) :=
  (58992264727/3814697265625:ℝ)*(1-z)^5*(1-v)^7+
  (367023415589/3814697265625:ℝ)*(1-z)^5*v^1*(1-v)^6+
  (961748274267/3814697265625:ℝ)*(1-z)^5*v^2*(1-v)^5+
  (272230534029/762939453125:ℝ)*(1-z)^5*v^3*(1-v)^4+
  (219906442929/762939453125:ℝ)*(1-z)^5*v^4*(1-v)^3+
  (481935054751/3814697265625:ℝ)*(1-z)^5*v^5*(1-v)^2+
  (90256596057/3814697265625:ℝ)*(1-z)^5*v^6*(1-v)^1+
  (414766523/3814697265625:ℝ)*(1-z)^5*v^7+
  (393074763829/1525878906250:ℝ)*z^1*(1-z)^4*(1-v)^7+
  (2454625065553/1525878906250:ℝ)*z^1*(1-z)^4*v^1*(1-v)^6+
  (6413931927909/1525878906250:ℝ)*z^1*(1-z)^4*v^2*(1-v)^5+
  (1797309774453/305175781250:ℝ)*z^1*(1-z)^4*v^3*(1-v)^4+
  (285408325247/61035156250:ℝ)*z^1*(1-z)^4*v^4*(1-v)^3+
  (15297482083063/7629394531250:ℝ)*z^1*(1-z)^4*v^5*(1-v)^2+
  (2829854963451/7629394531250:ℝ)*z^1*(1-z)^4*v^6*(1-v)^1+
  (7508391067/1525878906250:ℝ)*z^1*(1-z)^4*v^7+
  (10389510674389/12207031250000:ℝ)*z^2*(1-z)^3*(1-v)^7+
  (65089766126973/12207031250000:ℝ)*z^2*(1-z)^3*v^1*(1-v)^6+
  (170655513224669/12207031250000:ℝ)*z^2*(1-z)^3*v^2*(1-v)^5+
  (48022265294473/2441406250000:ℝ)*z^2*(1-z)^3*v^3*(1-v)^4+
  (38389761758923/2441406250000:ℝ)*z^2*(1-z)^3*v^4*(1-v)^3+
  (83546528894239/12207031250000:ℝ)*z^2*(1-z)^3*v^5*(1-v)^2+
  (16223850307543/12207031250000:ℝ)*z^2*(1-z)^3*v^6*(1-v)^1+
  (2349726903571/61035156250000:ℝ)*z^2*(1-z)^3*v^7+
  (56000376681931/48828125000000:ℝ)*z^3*(1-z)^2*(1-v)^7+
  (351211523492267/48828125000000:ℝ)*z^3*(1-z)^2*v^1*(1-v)^6+
  (921999090008051/48828125000000:ℝ)*z^3*(1-z)^2*v^2*(1-v)^5+
  (259923203054767/9765625000000:ℝ)*z^3*(1-z)^2*v^3*(1-v)^4+
  (208455199358517/9765625000000:ℝ)*z^3*(1-z)^2*v^4*(1-v)^3+
  (456881562911801/48828125000000:ℝ)*z^3*(1-z)^2*v^5*(1-v)^2+
  (90660176835257/48828125000000:ℝ)*z^3*(1-z)^2*v^6*(1-v)^1+
  (16130309565173/244140625000000:ℝ)*z^3*(1-z)^2*v^7+
  (135727560004487/195312500000000:ℝ)*z^4*(1-z)^1*(1-v)^7+
  (850041650500159/195312500000000:ℝ)*z^4*(1-z)^1*v^1*(1-v)^6+
  (2227689502281727/195312500000000:ℝ)*z^4*(1-z)^1*v^2*(1-v)^5+
  (626621314562659/39062500000000:ℝ)*z^4*(1-z)^1*v^3*(1-v)^4+
  (501013179656409/39062500000000:ℝ)*z^4*(1-z)^1*v^4*(1-v)^3+
  (1092964213775477/195312500000000:ℝ)*z^4*(1-z)^1*v^5*(1-v)^2+
  (214846558238909/195312500000000:ℝ)*z^4*(1-z)^1*v^6*(1-v)^1+
  (7216103429597/195312500000000:ℝ)*z^4*(1-z)^1*v^7+
  (613741538846073/3906250000000000:ℝ)*z^5*(1-v)^7+
  (3827745947703761/3906250000000000:ℝ)*z^5*v^1*(1-v)^6+
  (9978245167330033/3906250000000000:ℝ)*z^5*v^2*(1-v)^5+
  (2786528564891261/781250000000000:ℝ)*z^5*v^3*(1-v)^4+
  (2203740943797511/781250000000000:ℝ)*z^5*v^4*(1-v)^3+
  (4714556383736283/3906250000000000:ℝ)*z^5*v^5*(1-v)^2+
  (882550137985011/3906250000000000:ℝ)*z^5*v^6*(1-v)^1+
  (18292393172323/3906250000000000:ℝ)*z^5*v^7

theorem early_below {r t : ℝ} (rl : 16/25 ≤ r) (rh : r ≤ 3/4)
    (tl : (1:ℝ) ≤ t) (th : t ≤ (27/25:ℝ)) : Symmetric.Q r t < 0 := by
  let z := (r-16/25)/(11/100)
  let v := (t-(1:ℝ))/(2/25:ℝ)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have vl : 0 ≤ v := by dsimp [v]; linarith
  have vh : 0 ≤ 1-v := by dsimp [v]; linarith
  have nn : 0 ≤ earlyBelowCertificate z v := by unfold earlyBelowCertificate; positivity
  have identity : -Symmetric.Q r t = (414766523/3814697265625:ℝ)+earlyBelowCertificate z v := by
    dsimp [z,v,earlyBelowCertificate,Symmetric.Q,Symmetric.alpha,Symmetric.beta]
    ring
  linarith

private def earlyLeftCertificate (z v : ℝ) :=
  (14356099/2441406250:ℝ)*(1-z)^4*(1-v)^4+
  (183619583/4882812500:ℝ)*(1-z)^4*v^1*(1-v)^3+
  (761998191/9765625000:ℝ)*(1-z)^4*v^2*(1-v)^2+
  (2608254741/39062500000:ℝ)*(1-z)^4*v^3*(1-v)^1+
  (3198092633/156250000000:ℝ)*(1-z)^4*v^4+
  (338070047/2441406250:ℝ)*z^1*(1-z)^3*(1-v)^4+
  (5950733799/9765625000:ℝ)*z^1*(1-z)^3*v^1*(1-v)^3+
  (19513233141/19531250000:ℝ)*z^1*(1-z)^3*v^2*(1-v)^2+
  (56563974961/78125000000:ℝ)*z^1*(1-z)^3*v^3*(1-v)^1+
  (12238950927/62500000000:ℝ)*z^1*(1-z)^3*v^4+
  (7249654683/19531250000:ℝ)*z^2*(1-z)^2*(1-v)^4+
  (122460439573/78125000000:ℝ)*z^2*(1-z)^2*v^1*(1-v)^3+
  (96796163031/39062500000:ℝ)*z^2*(1-z)^2*v^2*(1-v)^2+
  (135801880713/78125000000:ℝ)*z^2*(1-z)^2*v^3*(1-v)^1+
  (1141484877349/2500000000000:ℝ)*z^2*(1-z)^2*v^4+
  (27100395953/78125000000:ℝ)*z^3*(1-z)^1*(1-v)^4+
  (450947385373/312500000000:ℝ)*z^3*(1-z)^1*v^1*(1-v)^3+
  (1405870486619/625000000000:ℝ)*z^3*(1-z)^1*v^2*(1-v)^2+
  (3893162788109/2500000000000:ℝ)*z^3*(1-z)^1*v^3*(1-v)^1+
  (1010047847371/2500000000000:ℝ)*z^3*(1-z)^1*v^4+
  (33831147453/312500000000:ℝ)*z^4*(1-v)^4+
  (558927174873/1250000000000:ℝ)*z^4*v^1*(1-v)^3+
  (865299291997/1250000000000:ℝ)*z^4*v^2*(1-v)^2+
  (1190251815371/2500000000000:ℝ)*z^4*v^3*(1-v)^1+
  (1198666229/9765625000:ℝ)*z^4*v^4

theorem early_left {r t : ℝ} (rl : 16/25 ≤ r) (rh : r ≤ 3/4)
    (tl : (27/25:ℝ) ≤ t) (th : t ≤ (109/100:ℝ)) : 0 < Symmetric.alpha r t*(-1/5)+Symmetric.beta r t := by
  let z := (r-16/25)/(11/100)
  let v := (t-(27/25:ℝ))/(1/100:ℝ)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have vl : 0 ≤ v := by dsimp [v]; linarith
  have vh : 0 ≤ 1-v := by dsimp [v]; linarith
  have nn : 0 ≤ earlyLeftCertificate z v := by unfold earlyLeftCertificate; positivity
  have identity : Symmetric.alpha r t*(-1/5)+Symmetric.beta r t = (14356099/2441406250:ℝ)+earlyLeftCertificate z v := by
    dsimp [z,v,earlyLeftCertificate,Symmetric.Q,Symmetric.alpha,Symmetric.beta]
    ring
  linarith

private def earlyRightCertificate (z v : ℝ) :=
  (1440129851/62500000000:ℝ)*(1-z)^4*(1-v)^4+
  (1390538987/15625000000:ℝ)*(1-z)^4*v^1*(1-v)^3+
  (4020890721/31250000000:ℝ)*(1-z)^4*v^2*(1-v)^2+
  (1289446333/15625000000:ℝ)*(1-z)^4*v^3*(1-v)^1+
  (1238033349/62500000000:ℝ)*(1-z)^4*v^4+
  (7862957339/15625000000:ℝ)*z^1*(1-z)^3*(1-v)^4+
  (7907449409/3906250000:ℝ)*z^1*(1-z)^3*v^1*(1-v)^3+
  (23854834851/7812500000:ℝ)*z^1*(1-z)^3*v^2*(1-v)^2+
  (6396391229/3125000000:ℝ)*z^1*(1-z)^3*v^3*(1-v)^1+
  (32156520859/62500000000:ℝ)*z^1*(1-z)^3*v^4+
  (37906722729/31250000000:ℝ)*z^2*(1-z)^2*(1-v)^4+
  (76562923427/15625000000:ℝ)*z^2*(1-z)^2*v^1*(1-v)^3+
  (115968297921/15625000000:ℝ)*z^2*(1-z)^2*v^2*(1-v)^2+
  (15612311573/3125000000:ℝ)*z^2*(1-z)^2*v^3*(1-v)^1+
  (630490476529/500000000000:ℝ)*z^2*(1-z)^2*v^4+
  (1992511497/1953125000:ℝ)*z^3*(1-z)^1*(1-v)^4+
  (258108151641/62500000000:ℝ)*z^3*(1-z)^1*v^1*(1-v)^3+
  (783535661023/125000000000:ℝ)*z^3*(1-z)^1*v^2*(1-v)^2+
  (2114027944153/500000000000:ℝ)*z^3*(1-z)^1*v^3*(1-v)^1+
  (534667688607/500000000000:ℝ)*z^3*(1-z)^1*v^4+
  (4498165569/15625000000:ℝ)*z^4*(1-v)^4+
  (291801909541/250000000000:ℝ)*z^4*v^1*(1-v)^3+
  (443592995249/250000000000:ℝ)*z^4*v^2*(1-v)^2+
  (599327462207/500000000000:ℝ)*z^4*v^3*(1-v)^1+
  (18975502901/62500000000:ℝ)*z^4*v^4

theorem early_right {r t : ℝ} (rl : 16/25 ≤ r) (rh : r ≤ 3/4)
    (tl : (27/25:ℝ) ≤ t) (th : t ≤ (109/100:ℝ)) : 0 < Symmetric.alpha r t*3+Symmetric.beta r t := by
  let z := (r-16/25)/(11/100)
  let v := (t-(27/25:ℝ))/(1/100:ℝ)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have vl : 0 ≤ v := by dsimp [v]; linarith
  have vh : 0 ≤ 1-v := by dsimp [v]; linarith
  have nn : 0 ≤ earlyRightCertificate z v := by unfold earlyRightCertificate; positivity
  have identity : Symmetric.alpha r t*3+Symmetric.beta r t = (1238033349/62500000000:ℝ)+earlyRightCertificate z v := by
    dsimp [z,v,earlyRightCertificate,Symmetric.Q,Symmetric.alpha,Symmetric.beta]
    ring
  linarith

private def earlyCoeff0 (r : ℝ) :=
  (-3753197/500000:ℝ)*r^5+
  (20389579349/1250000000:ℝ)*r^4+
  (13136725039/2500000000:ℝ)*r^3+
  (-204705987001831/6250000000000:ℝ)*r^2+
  (77747817790819/3125000000000:ℝ)*r^1+
  (-36327551224031/6250000000000:ℝ)

private def earlyCoeff0Certificate (z : ℝ) :=
  (11206560892401/7812500000000000:ℝ)*(1-z)^5+
  (122409213220639/3906250000000000:ℝ)*z^1*(1-z)^4+
  (5233099651244417/62500000000000000:ℝ)*z^2*(1-z)^3+
  (774712133770393/7812500000000000:ℝ)*z^3*(1-z)^2+
  (1604592833413699/25000000000000000:ℝ)*z^4*(1-z)^1+
  (1170434038598917/62500000000000000:ℝ)*z^5

private theorem earlyCoeff0_pos {r : ℝ} (rl : 16/25 ≤ r) (rh : r ≤ 3/4) :
    0 < earlyCoeff0 r := by
  let z := (r-16/25)/(11/100)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have nn : 0 ≤ earlyCoeff0Certificate z := by unfold earlyCoeff0Certificate; positivity
  have identity : earlyCoeff0 r = (11206560892401/7812500000000000:ℝ)+earlyCoeff0Certificate z := by
    dsimp [z,earlyCoeff0,earlyCoeff0Certificate]
    ring
  linarith

private def earlyCoeff1 (r : ℝ) :=
  (-20699/5000:ℝ)*r^5+
  (90495421/2500000:ℝ)*r^4+
  (-131083229/5000000:ℝ)*r^3+
  (-5649713180613/62500000000:ℝ)*r^2+
  (4378555893237/31250000000:ℝ)*r^1+
  (-3191889620413/62500000000:ℝ)

private def earlyCoeff1Certificate (z : ℝ) :=
  (12993411329587/78125000000000:ℝ)*(1-z)^5+
  (147108955165151/39062500000000:ℝ)*z^1*(1-z)^4+
  (7901913866275571/625000000000000:ℝ)*z^2*(1-z)^3+
  (5331963833805471/312500000000000:ℝ)*z^3*(1-z)^2+
  (2607780222477003/250000000000000:ℝ)*z^4*(1-z)^1+
  (47112471653697/19531250000000:ℝ)*z^5

private theorem earlyCoeff1_pos {r : ℝ} (rl : 16/25 ≤ r) (rh : r ≤ 3/4) :
    0 < earlyCoeff1 r := by
  let z := (r-16/25)/(11/100)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have nn : 0 ≤ earlyCoeff1Certificate z := by unfold earlyCoeff1Certificate; positivity
  have identity : earlyCoeff1 r = (12993411329587/78125000000000:ℝ)+earlyCoeff1Certificate z := by
    dsimp [z,earlyCoeff1,earlyCoeff1Certificate]
    ring
  linarith

private def earlyCoeff2 (r : ℝ) :=
  (889/50:ℝ)*r^5+
  (-139241/12500:ℝ)*r^4+
  (-2009181/25000:ℝ)*r^3+
  (-22677309471/625000000:ℝ)*r^2+
  (67376719029/312500000:ℝ)*r^1+
  (-62207827471/625000000:ℝ)

private def earlyCoeff2Certificate (z : ℝ) :=
  (1002209850369/781250000000:ℝ)*(1-z)^5+
  (2834907565641/195312500000:ℝ)*z^1*(1-z)^4+
  (269732621646857/6250000000000:ℝ)*z^2*(1-z)^3+
  (344772451890389/6250000000000:ℝ)*z^3*(1-z)^2+
  (20316868348609/625000000000:ℝ)*z^4*(1-z)^1+
  (90862559248471/12500000000000:ℝ)*z^5

private theorem earlyCoeff2_pos {r : ℝ} (rl : 16/25 ≤ r) (rh : r ≤ 3/4) :
    0 < earlyCoeff2 r := by
  let z := (r-16/25)/(11/100)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have nn : 0 ≤ earlyCoeff2Certificate z := by unfold earlyCoeff2Certificate; positivity
  have identity : earlyCoeff2 r = (1002209850369/781250000000:ℝ)+earlyCoeff2Certificate z := by
    dsimp [z,earlyCoeff2,earlyCoeff2Certificate]
    ring
  linarith

private def earlyCoeff3 (r : ℝ) :=
  (14/1:ℝ)*r^5+
  (-6389/125:ℝ)*r^4+
  (-11809/250:ℝ)*r^3+
  (166026127/1250000:ℝ)*r^2+
  (-1364973/625000:ℝ)*r^1+
  (-20491073/1250000:ℝ)

private def earlyCoeff3Certificate (z : ℝ) :=
  (13404909743/1562500000:ℝ)*(1-z)^5+
  (19675109001/390625000:ℝ)*z^1*(1-z)^4+
  (1438944955111/12500000000:ℝ)*z^2*(1-z)^3+
  (1609597926127/12500000000:ℝ)*z^3*(1-z)^2+
  (44228349879/625000000:ℝ)*z^4*(1-z)^1+
  (383105269737/25000000000:ℝ)*z^5

private theorem earlyCoeff3_pos {r : ℝ} (rl : 16/25 ≤ r) (rh : r ≤ 3/4) :
    0 < earlyCoeff3 r := by
  let z := (r-16/25)/(11/100)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have nn : 0 ≤ earlyCoeff3Certificate z := by unfold earlyCoeff3Certificate; positivity
  have identity : earlyCoeff3 r = (13404909743/1562500000:ℝ)+earlyCoeff3Certificate z := by
    dsimp [z,earlyCoeff3,earlyCoeff3Certificate]
    ring
  linarith

private def earlyCoeff4 (r : ℝ) :=
  (-62/5:ℝ)*r^4+
  (199/5:ℝ)*r^3+
  (1479703/12500:ℝ)*r^2+
  (-1706847/6250:ℝ)*r^1+
  (2199103/12500:ℝ)

private def earlyCoeff4Certificate (z : ℝ) :=
  (3270676027/100000000:ℝ)*(1-z)^4+
  (15175417151/125000000:ℝ)*z^1*(1-z)^3+
  (42489424451/250000000:ℝ)*z^2*(1-z)^2+
  (266357869/2500000:ℝ)*z^3*(1-z)^1+
  (20224169/800000:ℝ)*z^4

private theorem earlyCoeff4_pos {r : ℝ} (rl : 16/25 ≤ r) (rh : r ≤ 3/4) :
    0 < earlyCoeff4 r := by
  let z := (r-16/25)/(11/100)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have nn : 0 ≤ earlyCoeff4Certificate z := by unfold earlyCoeff4Certificate; positivity
  have identity : earlyCoeff4 r = (20224169/800000:ℝ)+earlyCoeff4Certificate z := by
    dsimp [z,earlyCoeff4,earlyCoeff4Certificate]
    ring
  linarith

private def earlyCoeff5 (r : ℝ) :=
  (8/1:ℝ)*r^4+
  (44/1:ℝ)*r^3+
  (-36999/625:ℝ)*r^2+
  (-88298/625:ℝ)*r^1+
  (131201/625:ℝ)

private def earlyCoeff5Certificate (z : ℝ) :=
  (1556349291/25000000:ℝ)*(1-z)^4+
  (1450065267/6250000:ℝ)*z^1*(1-z)^3+
  (4038141267/12500000:ℝ)*z^2*(1-z)^2+
  (24896623/125000:ℝ)*z^3*(1-z)^1+
  (1835173/40000:ℝ)*z^4

private theorem earlyCoeff5_pos {r : ℝ} (rl : 16/25 ≤ r) (rh : r ≤ 3/4) :
    0 < earlyCoeff5 r := by
  let z := (r-16/25)/(11/100)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have nn : 0 ≤ earlyCoeff5Certificate z := by unfold earlyCoeff5Certificate; positivity
  have identity : earlyCoeff5 r = (1835173/40000:ℝ)+earlyCoeff5Certificate z := by
    dsimp [z,earlyCoeff5,earlyCoeff5Certificate]
    ring
  linarith

private def earlyCoeff6 (r : ℝ) :=
  (-948/25:ℝ)*r^2+
  (1304/25:ℝ)*r^1+
  (2252/25:ℝ)

private def earlyCoeff6Certificate (z : ℝ) :=
  (6749421/125000:ℝ)*(1-z)^2+
  (270973/2500:ℝ)*z^1*(1-z)^1+
  (10787/200:ℝ)*z^2

private theorem earlyCoeff6_pos {r : ℝ} (rl : 16/25 ≤ r) (rh : r ≤ 3/4) :
    0 < earlyCoeff6 r := by
  let z := (r-16/25)/(11/100)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have nn : 0 ≤ earlyCoeff6Certificate z := by unfold earlyCoeff6Certificate; positivity
  have identity : earlyCoeff6 r = (10787/200:ℝ)+earlyCoeff6Certificate z := by
    dsimp [z,earlyCoeff6,earlyCoeff6Certificate]
    ring
  linarith

private def earlyCoeff7 (r : ℝ) :=
  (16/1:ℝ)*r^2+
  (32/1:ℝ)*r^1+
  (16/1:ℝ)

private def earlyCoeff7Certificate (z : ℝ) :=
  (13448/625:ℝ)*(1-z)^2+
  (30504/625:ℝ)*z^1*(1-z)^1+
  (17177/625:ℝ)*z^2

private theorem earlyCoeff7_pos {r : ℝ} (rl : 16/25 ≤ r) (rh : r ≤ 3/4) :
    0 < earlyCoeff7 r := by
  let z := (r-16/25)/(11/100)
  have zl : 0 ≤ z := by dsimp [z]; linarith
  have zh : 0 ≤ 1-z := by dsimp [z]; linarith
  have nn : 0 ≤ earlyCoeff7Certificate z := by unfold earlyCoeff7Certificate; positivity
  have identity : earlyCoeff7 r = (13448/625:ℝ)+earlyCoeff7Certificate z := by
    dsimp [z,earlyCoeff7,earlyCoeff7Certificate]
    ring
  linarith

theorem early_above {r t : ℝ} (rl : 16/25 ≤ r) (rh : r ≤ 3/4)
    (ht : 109/100 ≤ t) : 0 < Symmetric.Q r t := by
  let v := t-109/100
  have vp : 0 ≤ v := by dsimp [v]; linarith
  have identity : Symmetric.Q r t = earlyCoeff0 r*v^0+earlyCoeff1 r*v^1+earlyCoeff2 r*v^2+earlyCoeff3 r*v^3+earlyCoeff4 r*v^4+earlyCoeff5 r*v^5+earlyCoeff6 r*v^6+earlyCoeff7 r*v^7 := by
    dsimp [v,Symmetric.Q,earlyCoeff0,earlyCoeff1,earlyCoeff2,earlyCoeff3,earlyCoeff4,earlyCoeff5,earlyCoeff6,earlyCoeff7]
    ring
  have h0 := earlyCoeff0_pos rl rh
  have h1 := earlyCoeff1_pos rl rh
  have h2 := earlyCoeff2_pos rl rh
  have h3 := earlyCoeff3_pos rl rh
  have h4 := earlyCoeff4_pos rl rh
  have h5 := earlyCoeff5_pos rl rh
  have h6 := earlyCoeff6_pos rl rh
  have h7 := earlyCoeff7_pos rl rh
  rw [identity]
  positivity

end ContactElim.Compact
