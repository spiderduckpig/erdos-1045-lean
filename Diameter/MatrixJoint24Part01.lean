module

public import Diameter.MatrixJointCheck
public import Diameter.MatrixJointGram24
public import Diameter.MatrixFrame24
import Diameter.SecantBoxes24
import Diameter.BuildAfterIntervalProofC

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order24

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem prices : PairReady Frame24.values 12 := by decide +kernel

theorem symmetry : SymU 12 := by decide +kernel

end Erdos1045.SecantMatrix.Joint.Order24
