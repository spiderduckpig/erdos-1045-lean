module

public import Diameter.Defs
public import Diameter.StationaryAngles14
import Diameter.BuildAfterSecantWinner12

/-! # A feasible strict trial at order 14 -/

@[expose] public section

namespace Erdos1045.Stationary.Order14

theorem trial_exp_lt :
    Real.exp (((23588 / 100000 : ℚ) : ℝ) + Real.log ((14 : ℝ)^14)) < Δ (points root) := by
  have hp : 0 < Δ (points root) := Δ_pos_iff.mpr canonical.2.1
  have h := trial_lt
  rw [Real.log_div hp.ne' (by norm_num : (14:ℝ)^14 ≠ 0)] at h
  rw [show ((23588 / 100000 : ℚ) : ℝ) = (23588:ℝ) / 10^5 by norm_num]
  exact (Real.lt_log_iff_exp_lt hp).mp (lt_sub_iff_add_lt.mp h)

theorem trial_exp :
    ∃ z : Fin 14 → ℂ, Feasible z ∧
      Real.exp (((23588 / 100000 : ℚ) : ℝ) + Real.log ((14 : ℝ)^14)) ≤ Δ z :=
  ⟨points root, canonical.1, trial_exp_lt.le⟩

end Erdos1045.Stationary.Order14
