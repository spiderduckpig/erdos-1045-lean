module

public import Diameter.MatrixLoser22Input
import Diameter.MatrixLoser22Group0
import Diameter.BuildAfterMatrixRoot104Part1

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser22

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good216 : good 216 = true := by decide +kernel

theorem checked216 : test 216 0 45 = true := by
  have r0 : test 216 0 27 = true := by decide +kernel
  have r27 : test 216 27 11 = true := by decide +kernel
  have h38 : test 216 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 216 38 7 = true := by decide +kernel
  have h45 : test 216 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good48 : good 48 = true := by decide +kernel

theorem checked48 : test 48 0 45 = true := by
  have r0 : test 48 0 27 = true := by decide +kernel
  have r27 : test 48 27 11 = true := by decide +kernel
  have h38 : test 48 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 48 38 7 = true := by decide +kernel
  have h45 : test 48 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good88 : good 88 = true := by decide +kernel

theorem checked88 : test 88 0 45 = true := by
  have r0 : test 88 0 27 = true := by decide +kernel
  have r27 : test 88 27 11 = true := by decide +kernel
  have h38 : test 88 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 88 38 7 = true := by decide +kernel
  have h45 : test 88 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

end Erdos1045.SecantMatrix.Loser22
