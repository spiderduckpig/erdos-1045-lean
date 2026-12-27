module

public import Diameter.Defs
public import Diameter.StationaryValue12
public import Diameter.StationaryAngles

/-! # The stationary comparison inputs at order 12 -/

@[expose] public section

namespace Erdos1045.Stationary.Order12

open Grid

theorem rotation_weights_pos (k : Fin 12) : 0 < weights root k :=
  weights_positive root_mem (by decide +kernel) k

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem rotations :
    Secant.Rotations (Word.canonical 6) Secant.grid Secant.mid (points root) 0.02 0.02 :=
  Grid.rotations root_mem (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem energy_le :
    Secant.energy Secant.gridWeight (Secant.tangent (m := 6) Secant.grid (points root)) ≤
      2 * 0.10^2 :=
  Grid.reference_energy (m := 6) root_mem (by decide +kernel)

theorem trial_lt :
    (25473:ℝ) / 10^5 < Real.log (Δ (points root) / (12:ℝ)^12) :=
  lt_trans (by norm_num [target] : (25473:ℝ) / 10^5 < (target:ℝ)) value_bounds.1

theorem trial_lt_M :
    (25473:ℝ) / 10^5 < Real.log (M 12 / (12:ℝ)^12) :=
  trial_lt.trans_le (Real.log_le_log
    (div_pos (Δ_pos_iff.mpr canonical.2.1) (by norm_num))
    (div_le_div_of_nonneg_right (Δ_le_M canonical.1) (by norm_num)))

end Erdos1045.Stationary.Order12
