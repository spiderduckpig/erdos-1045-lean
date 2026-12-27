module

public import Diameter.MatrixLoser18Input
import Diameter.MatrixLoser18Group5

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good10 : good 10 = true := by decide +kernel

theorem checked10 : test 10 0 37 = true := by
  have r0 : test 10 0 27 = true := by decide +kernel
  have r27 : test 10 27 10 = true := by decide +kernel
  have h37 : test 10 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good4 : good 4 = true := by decide +kernel

theorem checked4 : test 4 0 37 = true := by
  have r0 : test 4 0 27 = true := by decide +kernel
  have r27 : test 4 27 10 = true := by decide +kernel
  have h37 : test 4 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good2 : good 2 = true := by decide +kernel

theorem checked2 : test 2 0 37 = true := by
  have r0 : test 2 0 27 = true := by decide +kernel
  have r27 : test 2 27 10 = true := by decide +kernel
  have h37 : test 2 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

end Erdos1045.SecantMatrix.Loser18
