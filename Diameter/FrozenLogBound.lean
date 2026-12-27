module

public import Diameter.Defs
public import Diameter.FrozenLogBend

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real Finset

variable {n : ℕ} [NeZero n] {D : ℝ → Tail.Pair n → ℂ} {x : ℝ}

theorem curve_nonzero (h : Tail.CurveBounds D x) (i : Tail.Pair n) : 1 + D x i ≠ 0 :=
  one_add_ne_zero ((h.peak i).trans_lt (by norm_num))

theorem curve_deriv (h : Tail.CurveBounds D x) :
    ContinuousAt (deriv (fun t => logObjective (D t))) x :=
  (log_bend h.smooth (curve_nonzero h)).continuousAt

theorem curve_negative (h : Tail.CurveBounds D x) :
    deriv (deriv (fun t => logObjective (D t))) x < -0.30 := by
  have hc : (∑ i, ‖deriv (deriv D) x i‖ * ‖D x i‖) ≤ (0.1 + 0.708 * 1.10) * 1.4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow]
    refine (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖deriv (deriv D) x i‖)
      (fun i => ‖D x i‖)).trans ?_
    exact mul_le_mul h.accel h.size (by positivity) (sq_nonneg _)
  have hb : deriv (deriv (fun t => quadObjective (D t))) x ≤ -2 + 0.04 + 0.29 := h.bend
  rw [(quad_bend h.smooth).deriv] at hb
  rw [(log_bend h.smooth (curve_nonzero h)).deriv]
  have hr : (∑ i, logAccel (D x i) (deriv D x i) (deriv (deriv D) x i)) -
      (∑ i, polyAccel (D x i) (deriv D x i) (deriv (deriv D) x i)) < 1.37 := by
    apply tail_cost (q := 0.35) (d := 1.10) (by norm_num) le_rfl le_rfl
    rw [← sum_sub_distrib]
    refine (sum_le_sum fun i _ => accel_cost (h.peak i) _ _).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have hd := h.speed
    unfold sizeSq at hd
    linarith only [hc, hd]
  linarith only [hr, hb]

end Erdos1045.Frozen
