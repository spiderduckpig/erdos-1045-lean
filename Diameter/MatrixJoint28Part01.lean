module

public import Diameter.MatrixJointCheck
public import Diameter.MatrixJointGram28
public import Diameter.MatrixFrame28
import Diameter.SecantBoxes28

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order28

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem prices : PairReady Frame28.values 14 := by decide +kernel

theorem symmetry : SymU 14 := by decide +kernel

end Erdos1045.SecantMatrix.Joint.Order28
