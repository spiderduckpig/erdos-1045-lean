module

public import Diameter.Defs
public import Diameter.StationaryValue14
public import Diameter.StationaryAngles

/-! # The stationary comparison inputs at order 14 -/

@[expose] public section

namespace Erdos1045.Stationary.Order14

open Grid

theorem rotation_weights_pos (k : Fin 14) : 0 < weights root k :=
  weights_positive root_mem (by decide +kernel) k

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem rotations :
    Secant.Rotations (Word.canonical 7) Secant.grid Secant.mid (points root) 0.02 0.02 :=
  Grid.rotations root_mem (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem energy_le :
    Secant.energy Secant.gridWeight (Secant.tangent (m := 7) Secant.grid (points root)) ≤
      2 * 0.10^2 :=
  Grid.reference_energy (m := 7) root_mem (by decide +kernel)

theorem trial_lt :
    (23588:ℝ) / 10^5 < Real.log (Δ (points root) / (14:ℝ)^14) :=
  lt_trans (by norm_num [target] : (23588:ℝ) / 10^5 < (target:ℝ)) value_bounds.1

theorem trial_lt_M :
    (23588:ℝ) / 10^5 < Real.log (M 14 / (14:ℝ)^14) :=
  trial_lt.trans_le (Real.log_le_log
    (div_pos (Δ_pos_iff.mpr canonical.2.1) (by norm_num))
    (div_le_div_of_nonneg_right (Δ_le_M canonical.1) (by norm_num)))

end Erdos1045.Stationary.Order14
