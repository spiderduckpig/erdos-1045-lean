module

public import Diameter.StationaryOrder26
public import Diameter.StationaryAngles
import Diameter.BuildAfterSecantRootPrices20

@[expose] public section

namespace Erdos1045.Stationary.Order26

open Grid

theorem multipliers_pos (k : Fin 26) : 0 < weights root k :=
  weights_positive root_mem (by decide +kernel) k

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem rotations :
    Secant.Rotations (Word.canonical 13) Secant.grid Secant.mid (points root) 0.02 0.02 :=
  Grid.rotations root_mem (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem energy_le :
    Secant.energy Secant.gridWeight (Secant.tangent (m := 13) Secant.grid (points root)) ≤
      2 * 0.10^2 :=
  Grid.reference_energy (m := 13) root_mem (by decide +kernel)

end Erdos1045.Stationary.Order26
