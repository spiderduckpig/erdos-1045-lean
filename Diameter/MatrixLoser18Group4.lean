module

public import Diameter.MatrixLoser18Input
import Diameter.MatrixLoser18Group3

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good74 : good 74 = true := by decide +kernel

theorem checked74 : test 74 0 37 = true := by
  have r0 : test 74 0 27 = true := by decide +kernel
  have r27 : test 74 27 10 = true := by decide +kernel
  have h37 : test 74 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good38 : good 38 = true := by decide +kernel

theorem checked38 : test 38 0 37 = true := by
  have r0 : test 38 0 27 = true := by decide +kernel
  have r27 : test 38 27 10 = true := by decide +kernel
  have h37 : test 38 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good170 : good 170 = true := by decide +kernel

theorem checked170 : test 170 0 37 = true := by
  have r0 : test 170 0 27 = true := by decide +kernel
  have r27 : test 170 27 10 = true := by decide +kernel
  have h37 : test 170 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

end Erdos1045.SecantMatrix.Loser18
