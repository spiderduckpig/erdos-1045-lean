module

public import Diameter.MatrixLoser22Input
import Diameter.MatrixLoser22Group3
import Diameter.BuildAfterMatrixRoot106Part1

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser22

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good12 : good 12 = true := by decide +kernel

theorem checked12 : test 12 0 45 = true := by
  have r0 : test 12 0 27 = true := by decide +kernel
  have r27 : test 12 27 11 = true := by decide +kernel
  have h38 : test 12 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 12 38 7 = true := by decide +kernel
  have h45 : test 12 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good16 : good 16 = true := by decide +kernel

theorem checked16 : test 16 0 45 = true := by
  have r0 : test 16 0 27 = true := by decide +kernel
  have r27 : test 16 27 11 = true := by decide +kernel
  have h38 : test 16 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 16 38 7 = true := by decide +kernel
  have h45 : test 16 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

end Erdos1045.SecantMatrix.Loser22
