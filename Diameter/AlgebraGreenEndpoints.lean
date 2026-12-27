module

public import Diameter.BoxGreen
public import Diameter.IntervalInverse
public import Mathlib.Analysis.Real.Pi.Bounds
import Diameter.BuildAfterFiltersRows

/-!
# Endpoint values for the continuous Green function

The trigonometric values are enclosed by Taylor polynomials with
rational remainders. Each proposed logarithm enclosure is checked by
exponentiating its endpoints.
-/

@[expose] public section

namespace Erdos1045.Box.Green

open Real

namespace Endpoint

def halfPi : QI := ⟨157079632/10^8, 157079633/10^8⟩

theorem halfPi_holds : halfPi.Holds (π/2) := by
  norm_num [halfPi, QI.Holds]
  constructor <;> linarith [pi_gt_d20, pi_lt_d20]

def enclosure (x l : QI) : QI :=
  QI.point (-(1/2)) * x.cos 14 * (QI.point 1 + l) +
    QI.point (1/2) * (halfPi - x) * x.sin 14

theorem encloses {t : ℝ} (x l : QI) (hx : x.Holds t)
    (hl : (QI.point 2 * x.sin 14).LogOK l 14) : (enclosure x l).Holds (K t) := by
  have hy := (((QI.holds_point 2).mul (hx.sin 14)).log_of_check 14 hl)
  have hh := ((((QI.holds_point (-(1/2))).mul (hx.cos 14)).mul
    ((QI.holds_point 1).add hy))).add (((QI.holds_point (1/2)).mul
    (halfPi_holds.sub hx)).mul (hx.sin 14))
  simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, enclosure, K] using hh

theorem lower {t : ℝ} (x l : QI) (a : ℚ) (hx : x.Holds t)
    (hl : (QI.point 2 * x.sin 14).LogOK l 14) (ha : a < (enclosure x l).lo) :
    (a : ℝ) < K t :=
  (QI.holds_point a).lt_of_hi_lt_lo (encloses x l hx hl) ha

theorem upper {t : ℝ} (x l : QI) (a : ℚ) (hx : x.Holds t)
    (hl : (QI.point 2 * x.sin 14).LogOK l 14) (ha : (enclosure x l).hi < a) :
    K t < (a : ℝ) :=
  (encloses x l hx hl).lt_of_hi_lt_lo (QI.holds_point a) ha

end Endpoint

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

theorem K_pi_div_twelve : 0.0044 < K (π / 12) := by
  have hx : (⟨26179938/10^8, 26179939/10^8⟩ : QI).Holds (π / 12) := by
    norm_num [QI.Holds]
    constructor <;> linarith [pi_gt_d20, pi_lt_d20]
  have h := Endpoint.lower ⟨26179938/10^8, 26179939/10^8⟩
    ⟨-658481/10^6, -658476/10^6⟩ (44/10000) hx (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem K_pi_div_four : K (π / 4) < -0.198 := by
  have hx : (⟨78539816/10^8, 78539817/10^8⟩ : QI).Holds (π / 4) := by
    norm_num [QI.Holds]
    constructor <;> linarith [pi_gt_d20, pi_lt_d20]
  have h := Endpoint.upper ⟨78539816/10^8, 78539817/10^8⟩
    ⟨346571/10^6, 346576/10^6⟩ (-198/1000) hx (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem K_835 : K (0.835) < -0.195 := by
  have hx : (⟨83500000/10^8, 83500001/10^8⟩ : QI).Holds (0.835) := by
    norm_num [QI.Holds]
  have h := Endpoint.upper ⟨83500000/10^8, 83500001/10^8⟩
    ⟨393790/10^6, 393795/10^6⟩ (-195/1000) hx (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem K_pi_div_three : K (π / 3) < -0.160 := by
  have hx : (⟨104719755/10^8, 104719756/10^8⟩ : QI).Holds (π / 3) := by
    norm_num [QI.Holds]
    constructor <;> linarith [pi_gt_d20, pi_lt_d20]
  have h := Endpoint.upper ⟨104719755/10^8, 104719756/10^8⟩
    ⟨549304/10^6, 549309/10^6⟩ (-160/1000) hx (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem K_1064 : K (1.064) < -0.1567 := by
  have hx : (⟨106400000/10^8, 106400001/10^8⟩ : QI).Holds (1.064) := by
    norm_num [QI.Holds]
  have h := Endpoint.upper ⟨106400000/10^8, 106400001/10^8⟩
    ⟨558818/10^6, 558823/10^6⟩ (-1567/10000) hx (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem K_five_pi_div_twelve : K (5 * π / 12) < -0.0881 := by
  have hx : (⟨130899693/10^8, 130899694/10^8⟩ : QI).Holds (5 * π / 12) := by
    norm_num [QI.Holds]
    constructor <;> linarith [pi_gt_d20, pi_lt_d20]
  have h := Endpoint.upper ⟨130899693/10^8, 130899694/10^8⟩
    ⟨658476/10^6, 658481/10^6⟩ (-881/10000) hx (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem cos_103 : cos 1.03 < 0.52 := by
  have hx : (QI.point (103/100)).Holds 1.03 := by norm_num [QI.point, QI.Holds]
  have h := (hx.cos 14).lt_of_hi_lt_lo (QI.holds_point (52/100)) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Erdos1045.Box.Green
