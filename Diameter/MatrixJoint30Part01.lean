module

public import Diameter.MatrixJointCheck
public import Diameter.MatrixJointGram30
public import Diameter.MatrixFrame30
import Diameter.BuildGroup0103

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order30

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem prices : PairReady Frame30.values 15 := by decide +kernel

theorem symmetry : SymU 15 := by decide +kernel

end Erdos1045.SecantMatrix.Joint.Order30
