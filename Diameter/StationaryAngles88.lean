module

public import Diameter.StationaryOrder88
public import Diameter.StationaryAngles
import Diameter.BuildAfterIntervalPotentialProofF

@[expose] public section

namespace Erdos1045.Stationary.Order88

open Grid

theorem multipliers_pos (k : Fin 88) : 0 < weights root k :=
  weights_positive root_mem weights_checked k

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem rotations :
    Secant.Rotations (Word.canonical 44) Secant.grid Secant.mid (points root) 0.02 0.02 :=
  Grid.rotations root_mem (by decide +kernel)

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8000 in
theorem energy_le :
    Secant.energy Secant.gridWeight (Secant.tangent (m := 44) Secant.grid (points root)) ≤
      2 * 0.10^2 :=
  Grid.reference_energy (m := 44) root_mem (by decide +kernel)

end Erdos1045.Stationary.Order88
