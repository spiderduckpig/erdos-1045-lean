module

public import Diameter.MatrixLoser16Word44
import Diameter.MatrixLoser16A

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser16

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem checked10 : directRows 10 0 33 = true := by
  have first : directRows 10 0 23 = true := by decide +kernel
  have last : directRows 10 23 10 = true := by decide +kernel
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

theorem checked4 : directRows 4 0 33 = true := by
  have first : directRows 4 0 23 = true := by decide +kernel
  have last : directRows 4 23 10 = true := by decide +kernel
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

theorem checked2 : directRows 2 0 33 = true := by
  have first : directRows 2 0 23 = true := by decide +kernel
  have last : directRows 2 23 10 = true := by decide +kernel
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

theorem checked0 : directRows 0 0 33 = true := by
  have first : directRows 0 0 23 = true := by decide +kernel
  have last : directRows 0 23 10 = true := by decide +kernel
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

end Erdos1045.SecantMatrix.Loser16
