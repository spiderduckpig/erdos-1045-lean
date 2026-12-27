module

public import Diameter.Defs
public import Diameter.BoxChartRange
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Chart.Domain

open Real Frozen

variable {n : ℝ}

theorem smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D h r : X → ℝ} {x : X} {k : WithTop ℕ∞}
    (hd : Domain n (D x) (h x) (r x))
    (hD : ContDiffAt ℝ k D x) (hh : ContDiffAt ℝ k h x) (hr : ContDiffAt ℝ k r x) :
    ContDiffAt ℝ k (fun y => G (D y) (h y) (r y)) x := by
  have he : ContDiffAt ℝ k (fun y => E (D y) (h y) (r y)) x := (hD.mul hh.sin).add hr
  have hf : ContDiffAt ℝ k (fun y => 4 - E (D y) (h y) (r y) ^ 2) x :=
    contDiffAt_const.sub (he.pow 2)
  exact (hf.sqrt hd.radicand.ne').sub (hD.mul hh.cos)

theorem lipschitz {D h r r' : ℝ} (hd : Domain n D h r)
    (hr' : |r'| ≤ 36.61 / n ^ 2) :
    |G D h r - G D h r'| ≤ 54 * kappa n / n ^ 2 * |r - r'| := by
  have hd' : Domain n D h r' := { hd with radius := hr' }
  have hf := add_pos hd.F_pos hd'.F_pos
  have hs := small_pos hd.hn
  have hw : |E D h r + E D h r'| ≤
      54 * small n * (F (E D h r) + F (E D h r')) := by
    refine (abs_add_le _ _).trans ?_
    have hl : 3.99996 ≤ F (E D h r) + F (E D h r') := by linarith [hd.F_lower, hd'.F_lower]
    linarith only [hd.E_small, hd'.E_small, mul_le_mul_of_nonneg_left hl hs.le, hs]
  have he : (G D h r - G D h r') * (F (E D h r) + F (E D h r')) =
      -(E D h r + E D h r') * (r - r') := by
    rw [show r - r' = E D h r - E D h r' by unfold E; ring]
    unfold G
    linear_combination hd.F_sq - hd'.F_sq
  rw [mul_div_assoc, ← small]
  apply le_of_mul_le_mul_right _ hf
  rw [← abs_of_pos hf, ← abs_mul, abs_of_pos hf, he, abs_mul, abs_neg, mul_right_comm]
  exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)

end Erdos1045.Box.Chart.Domain
