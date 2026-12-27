module

public import Diameter.MatrixLoser20Input
import Diameter.BuildAfterMatrixRoot92Part1

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good48 : good 48 = true := by decide +kernel

theorem checked48 : test 48 0 41 = true := by
  have r0 : test 48 0 27 = true := by decide +kernel
  have r27 : test 48 27 11 = true := by decide +kernel
  have h38 : test 48 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 48 38 3 = true := by decide +kernel
  have h41 : test 48 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good88 : good 88 = true := by decide +kernel

theorem checked88 : test 88 0 41 = true := by
  have r0 : test 88 0 27 = true := by decide +kernel
  have r27 : test 88 27 11 = true := by decide +kernel
  have h38 : test 88 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 88 38 3 = true := by decide +kernel
  have h41 : test 88 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good24 : good 24 = true := by decide +kernel

theorem checked24 : test 24 0 41 = true := by
  have r0 : test 24 0 27 = true := by decide +kernel
  have r27 : test 24 27 11 = true := by decide +kernel
  have h38 : test 24 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 24 38 3 = true := by decide +kernel
  have h41 : test 24 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
