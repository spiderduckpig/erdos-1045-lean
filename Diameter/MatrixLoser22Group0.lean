module

public import Diameter.MatrixLoser22Input
import Diameter.BuildAfterMatrixRoot102Part3

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser22

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good56 : good 56 = true := by decide +kernel

theorem checked56 : test 56 0 45 = true := by
  have r0 : test 56 0 27 = true := by decide +kernel
  have r27 : test 56 27 11 = true := by decide +kernel
  have h38 : test 56 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 56 38 7 = true := by decide +kernel
  have h45 : test 56 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good184 : good 184 = true := by decide +kernel

theorem checked184 : test 184 0 45 = true := by
  have r0 : test 184 0 27 = true := by decide +kernel
  have r27 : test 184 27 11 = true := by decide +kernel
  have h38 : test 184 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 184 38 7 = true := by decide +kernel
  have h45 : test 184 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good104 : good 104 = true := by decide +kernel

theorem checked104 : test 104 0 45 = true := by
  have r0 : test 104 0 27 = true := by decide +kernel
  have r27 : test 104 27 11 = true := by decide +kernel
  have h38 : test 104 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 104 38 7 = true := by decide +kernel
  have h45 : test 104 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

end Erdos1045.SecantMatrix.Loser22
