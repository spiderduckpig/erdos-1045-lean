module

public import Diameter.StationaryOrder46
public import Diameter.StationaryAngles
import Diameter.BuildAfterMatrixLoser14Input

@[expose] public section

namespace Erdos1045.Stationary.Order46

open Grid

theorem multipliers_pos (k : Fin 46) : 0 < weights root k :=
  weights_positive root_mem (by decide +kernel) k

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem rotations :
    Secant.Rotations (Word.canonical 23) Secant.grid Secant.mid (points root) 0.02 0.02 :=
  Grid.rotations root_mem (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem energy_le :
    Secant.energy Secant.gridWeight (Secant.tangent (m := 23) Secant.grid (points root)) ≤
      2 * 0.10^2 :=
  Grid.reference_energy (m := 23) root_mem (by decide +kernel)

end Erdos1045.Stationary.Order46
