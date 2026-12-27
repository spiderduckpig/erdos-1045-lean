module

public import Diameter.MatrixLoser18Input
import Diameter.BuildAfterMatrixRoot88Part0

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good24 : good 24 = true := by decide +kernel

theorem checked24 : test 24 0 37 = true := by
  have r0 : test 24 0 27 = true := by decide +kernel
  have r27 : test 24 27 10 = true := by decide +kernel
  have h37 : test 24 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good52 : good 52 = true := by decide +kernel

theorem checked52 : test 52 0 37 = true := by
  have r0 : test 52 0 27 = true := by decide +kernel
  have r27 : test 52 27 10 = true := by decide +kernel
  have h37 : test 52 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good44 : good 44 = true := by decide +kernel

theorem checked44 : test 44 0 37 = true := by
  have r0 : test 44 0 27 = true := by decide +kernel
  have r27 : test 44 27 10 = true := by decide +kernel
  have h37 : test 44 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

end Erdos1045.SecantMatrix.Loser18
