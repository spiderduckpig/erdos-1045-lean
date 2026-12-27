module

public import Diameter.Defs
public import Diameter.StationaryAngles12
import Diameter.BuildAfterWordCheck16

/-! # A feasible strict trial at order 12 -/

@[expose] public section

namespace Erdos1045.Stationary.Order12

theorem trial_exp_lt :
    Real.exp (((25473 / 100000 : ℚ) : ℝ) + Real.log ((12 : ℝ)^12)) < Δ (points root) := by
  have hp : 0 < Δ (points root) := Δ_pos_iff.mpr canonical.2.1
  have h := trial_lt
  rw [Real.log_div hp.ne' (by norm_num : (12:ℝ)^12 ≠ 0)] at h
  rw [show ((25473 / 100000 : ℚ) : ℝ) = (25473:ℝ) / 10^5 by norm_num]
  exact (Real.lt_log_iff_exp_lt hp).mp (lt_sub_iff_add_lt.mp h)

theorem trial_exp :
    ∃ z : Fin 12 → ℂ, Feasible z ∧
      Real.exp (((25473 / 100000 : ℚ) : ℝ) + Real.log ((12 : ℝ)^12)) ≤ Δ z :=
  ⟨points root, canonical.1, trial_exp_lt.le⟩

end Erdos1045.Stationary.Order12
