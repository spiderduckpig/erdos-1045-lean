module

public import Diameter.StationaryOrder16
public import Diameter.StationaryAngles
import Diameter.BuildGroup0100

@[expose] public section

namespace Erdos1045.Stationary.Order16

open Grid

theorem multipliers_pos (k : Fin 16) : 0 < weights root k :=
  weights_positive root_mem (by decide +kernel) k

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem rotations :
    Secant.Rotations (Word.canonical 8) Secant.grid Secant.mid (points root) 0.02 0.02 :=
  Grid.rotations root_mem (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem energy_le :
    Secant.energy Secant.gridWeight (Secant.tangent (m := 8) Secant.grid (points root)) ≤
      2 * 0.10^2 :=
  Grid.reference_energy (m := 8) root_mem (by decide +kernel)

end Erdos1045.Stationary.Order16
