module

public import Diameter.MatrixJointCheck
public import Diameter.MatrixJointGram26
public import Diameter.MatrixFrame26
import Diameter.SecantBoxes26

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order26

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem prices : PairReady Frame26.values 13 := by decide +kernel

theorem symmetry : SymU 13 := by decide +kernel

end Erdos1045.SecantMatrix.Joint.Order26
