module

public import Diameter.MatrixJointCheck
public import Diameter.MatrixJointGram32
public import Diameter.MatrixFrame32
import Diameter.SecantBoxes32

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order32

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem prices : PairReady Frame32.values 16 := by decide +kernel

theorem symmetry : SymU 16 := by decide +kernel

end Erdos1045.SecantMatrix.Joint.Order32
