module

public import Diameter.StationaryAngles116Part01

@[expose] public section

namespace Erdos1045.Stationary.Order116

open Grid

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8000 in
theorem energy_le :
    Secant.energy Secant.gridWeight (Secant.tangent (m := 58) Secant.grid (points root)) ≤
      2 * 0.10^2 :=
  Grid.reference_energy (m := 58) root_mem (by decide +kernel)

end Erdos1045.Stationary.Order116
