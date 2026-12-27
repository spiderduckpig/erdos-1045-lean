module

public import Diameter.StationaryOrder116
public import Diameter.StationaryAngles
import Diameter.BuildAfterStationarySamples118MidPart01

@[expose] public section

namespace Erdos1045.Stationary.Order116

open Grid

theorem multipliers_pos (k : Fin 116) : 0 < weights root k :=
  weights_positive root_mem weights_checked k

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 8000 in
theorem rotations :
    Secant.Rotations (Word.canonical 58) Secant.grid Secant.mid (points root) 0.02 0.02 :=
  Grid.rotations root_mem (by decide +kernel)

end Erdos1045.Stationary.Order116
