module

public import Diameter.MatrixJointCheck
public import Diameter.MatrixJointGram22
public import Diameter.MatrixFrame22
import Diameter.SecantBoxes22
import Diameter.BuildAfterStationarySamples106Mid

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order22

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem prices : PairReady Frame22.values 11 := by decide +kernel

theorem symmetry : SymU 11 := by decide +kernel

end Erdos1045.SecantMatrix.Joint.Order22
