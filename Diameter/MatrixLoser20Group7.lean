module

public import Diameter.MatrixLoser20Input
import Diameter.MatrixLoser20Group6
import Diameter.BuildAfterMatrixRoot96Part1

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good146 : good 146 = true := by decide +kernel

theorem checked146 : test 146 0 41 = true := by
  have r0 : test 146 0 27 = true := by decide +kernel
  have r27 : test 146 27 11 = true := by decide +kernel
  have h38 : test 146 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 146 38 3 = true := by decide +kernel
  have h41 : test 146 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good16 : good 16 = true := by decide +kernel

theorem checked16 : test 16 0 41 = true := by
  have r0 : test 16 0 27 = true := by decide +kernel
  have r27 : test 16 27 11 = true := by decide +kernel
  have h38 : test 16 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 16 38 3 = true := by decide +kernel
  have h41 : test 16 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good74 : good 74 = true := by decide +kernel

theorem checked74 : test 74 0 41 = true := by
  have r0 : test 74 0 27 = true := by decide +kernel
  have r27 : test 74 27 11 = true := by decide +kernel
  have h38 : test 74 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 74 38 3 = true := by decide +kernel
  have h41 : test 74 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
