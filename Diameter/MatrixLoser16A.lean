module

public import Diameter.MatrixLoser16Word12
import Diameter.MatrixLoser16Word44

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser16

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem checked36 : directRows 36 0 33 = true := by
  have first : directRows 36 0 23 = true := by decide +kernel
  have last : directRows 36 23 10 = true := by decide +kernel
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

theorem checked42 : directRows 42 0 33 = true := by
  have first : directRows 42 0 23 = true := by decide +kernel
  have last : directRows 42 23 10 = true := by decide +kernel
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

theorem checked8 : directRows 8 0 33 = true := by
  have first : directRows 8 0 23 = true := by decide +kernel
  have last : directRows 8 23 10 = true := by decide +kernel
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

theorem checked18 : directRows 18 0 33 = true := by
  have first : directRows 18 0 23 = true := by decide +kernel
  have last : directRows 18 23 10 = true := by decide +kernel
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

end Erdos1045.SecantMatrix.Loser16
