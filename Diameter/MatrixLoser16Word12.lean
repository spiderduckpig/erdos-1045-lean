module

public import Diameter.MatrixLoser16Direct
import Diameter.BuildAfterProjectionPSDRowsF

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser16

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem checked12 : directRows 12 0 33 = true := by
  have first : directRows 12 0 23 = true := by decide +kernel
  have last : directRows 12 23 10 = true := by decide +kernel
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

end Erdos1045.SecantMatrix.Loser16
