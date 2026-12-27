module

public import Diameter.MatrixLoser22Input
import Diameter.MatrixLoser22Group2
import Diameter.BuildAfterMatrixRoot104Part3

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser22

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good80 : good 80 = true := by decide +kernel

theorem checked80 : test 80 0 45 = true := by
  have r0 : test 80 0 27 = true := by decide +kernel
  have r27 : test 80 27 11 = true := by decide +kernel
  have h38 : test 80 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 80 38 7 = true := by decide +kernel
  have h45 : test 80 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good40 : good 40 = true := by decide +kernel

theorem checked40 : test 40 0 45 = true := by
  have r0 : test 40 0 27 = true := by decide +kernel
  have r27 : test 40 27 11 = true := by decide +kernel
  have h38 : test 40 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 40 38 7 = true := by decide +kernel
  have h45 : test 40 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good32 : good 32 = true := by decide +kernel

theorem checked32 : test 32 0 45 = true := by
  have r0 : test 32 0 27 = true := by decide +kernel
  have r27 : test 32 27 11 = true := by decide +kernel
  have h38 : test 32 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 32 38 7 = true := by decide +kernel
  have h45 : test 32 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

end Erdos1045.SecantMatrix.Loser22
