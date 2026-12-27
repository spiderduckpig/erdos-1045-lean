module

public import Diameter.MatrixLoser18Input
import Diameter.MatrixLoser18Group4

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good34 : good 34 = true := by decide +kernel

theorem checked34 : test 34 0 37 = true := by
  have r0 : test 34 0 27 = true := by decide +kernel
  have r27 : test 34 27 10 = true := by decide +kernel
  have h37 : test 34 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good8 : good 8 = true := by decide +kernel

theorem checked8 : test 8 0 37 = true := by
  have r0 : test 8 0 27 = true := by decide +kernel
  have r27 : test 8 27 10 = true := by decide +kernel
  have h37 : test 8 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good18 : good 18 = true := by decide +kernel

theorem checked18 : test 18 0 37 = true := by
  have r0 : test 18 0 27 = true := by decide +kernel
  have r27 : test 18 27 10 = true := by decide +kernel
  have h37 : test 18 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

end Erdos1045.SecantMatrix.Loser18
