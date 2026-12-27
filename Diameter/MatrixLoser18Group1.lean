module

public import Diameter.MatrixLoser18Input
import Diameter.MatrixLoser18Group0

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good76 : good 76 = true := by decide +kernel

theorem checked76 : test 76 0 37 = true := by
  have r0 : test 76 0 27 = true := by decide +kernel
  have r27 : test 76 27 10 = true := by decide +kernel
  have h37 : test 76 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good40 : good 40 = true := by decide +kernel

theorem checked40 : test 40 0 37 = true := by
  have r0 : test 40 0 27 = true := by decide +kernel
  have r27 : test 40 27 10 = true := by decide +kernel
  have h37 : test 40 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good12 : good 12 = true := by decide +kernel

theorem checked12 : test 12 0 37 = true := by
  have r0 : test 12 0 27 = true := by decide +kernel
  have r27 : test 12 27 10 = true := by decide +kernel
  have h37 : test 12 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

end Erdos1045.SecantMatrix.Loser18
