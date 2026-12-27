module

public import Diameter.StationaryAngles122Part01
import Diameter.BuildAfterStationaryValue122

@[expose] public section

namespace Erdos1045.Stationary.Order122

open Grid

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8000 in
theorem energy_le :
    Secant.energy Secant.gridWeight (Secant.tangent (m := 61) Secant.grid (points root)) ≤
      2 * 0.10^2 :=
  Grid.reference_energy (m := 61) root_mem (by decide +kernel)

end Erdos1045.Stationary.Order122
