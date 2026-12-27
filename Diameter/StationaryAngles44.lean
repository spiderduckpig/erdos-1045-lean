module

public import Diameter.StationaryOrder44
public import Diameter.StationaryAngles
import Diameter.BuildAfterStationaryAngles72

@[expose] public section

namespace Erdos1045.Stationary.Order44

open Grid

theorem multipliers_pos (k : Fin 44) : 0 < weights root k :=
  weights_positive root_mem (by decide +kernel) k

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem rotations :
    Secant.Rotations (Word.canonical 22) Secant.grid Secant.mid (points root) 0.02 0.02 :=
  Grid.rotations root_mem (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem energy_le :
    Secant.energy Secant.gridWeight (Secant.tangent (m := 22) Secant.grid (points root)) ≤
      2 * 0.10^2 :=
  Grid.reference_energy (m := 22) root_mem (by decide +kernel)

end Erdos1045.Stationary.Order44
