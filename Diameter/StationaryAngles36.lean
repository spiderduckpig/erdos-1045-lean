module

public import Diameter.StationaryOrder36
public import Diameter.StationaryAngles
import Diameter.BuildAfterIntervalScoresMedium

@[expose] public section

namespace Erdos1045.Stationary.Order36

open Grid

theorem multipliers_pos (k : Fin 36) : 0 < weights root k :=
  weights_positive root_mem (by decide +kernel) k

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem rotations :
    Secant.Rotations (Word.canonical 18) Secant.grid Secant.mid (points root) 0.02 0.02 :=
  Grid.rotations root_mem (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem energy_le :
    Secant.energy Secant.gridWeight (Secant.tangent (m := 18) Secant.grid (points root)) ≤
      2 * 0.10^2 :=
  Grid.reference_energy (m := 18) root_mem (by decide +kernel)

end Erdos1045.Stationary.Order36
