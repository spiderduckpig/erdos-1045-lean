module

public import Diameter.MatrixLoser18Input
import Diameter.MatrixLoser18Group1

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good84 : good 84 = true := by decide +kernel

theorem checked84 : test 84 0 37 = true := by
  have r0 : test 84 0 27 = true := by decide +kernel
  have r27 : test 84 27 10 = true := by decide +kernel
  have h37 : test 84 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good20 : good 20 = true := by decide +kernel

theorem checked20 : test 20 0 37 = true := by
  have r0 : test 20 0 27 = true := by decide +kernel
  have r27 : test 20 27 10 = true := by decide +kernel
  have h37 : test 20 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good82 : good 82 = true := by decide +kernel

theorem checked82 : test 82 0 37 = true := by
  have r0 : test 82 0 27 = true := by decide +kernel
  have r27 : test 82 27 10 = true := by decide +kernel
  have h37 : test 82 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

end Erdos1045.SecantMatrix.Loser18
