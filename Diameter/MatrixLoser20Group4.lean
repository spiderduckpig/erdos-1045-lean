module

public import Diameter.MatrixLoser20Input
import Diameter.MatrixLoser20Group3
import Diameter.BuildAfterMatrixRoot94Part1

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good84 : good 84 = true := by decide +kernel

theorem checked84 : test 84 0 41 = true := by
  have r0 : test 84 0 27 = true := by decide +kernel
  have r27 : test 84 27 11 = true := by decide +kernel
  have h38 : test 84 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 84 38 3 = true := by decide +kernel
  have h41 : test 84 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good72 : good 72 = true := by decide +kernel

theorem checked72 : test 72 0 41 = true := by
  have r0 : test 72 0 27 = true := by decide +kernel
  have r27 : test 72 27 11 = true := by decide +kernel
  have h38 : test 72 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 72 38 3 = true := by decide +kernel
  have h41 : test 72 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good148 : good 148 = true := by decide +kernel

theorem checked148 : test 148 0 41 = true := by
  have r0 : test 148 0 27 = true := by decide +kernel
  have r27 : test 148 27 11 = true := by decide +kernel
  have h38 : test 148 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 148 38 3 = true := by decide +kernel
  have h41 : test 148 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
