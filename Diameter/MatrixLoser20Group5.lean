module

public import Diameter.MatrixLoser20Input
import Diameter.MatrixLoser20Group4

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good82 : good 82 = true := by decide +kernel

theorem checked82 : test 82 0 41 = true := by
  have r0 : test 82 0 27 = true := by decide +kernel
  have r27 : test 82 27 11 = true := by decide +kernel
  have h38 : test 82 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 82 38 3 = true := by decide +kernel
  have h41 : test 82 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good12 : good 12 = true := by decide +kernel

theorem checked12 : test 12 0 41 = true := by
  have r0 : test 12 0 27 = true := by decide +kernel
  have r27 : test 12 27 11 = true := by decide +kernel
  have h38 : test 12 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 12 38 3 = true := by decide +kernel
  have h41 : test 12 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good36 : good 36 = true := by decide +kernel

theorem checked36 : test 36 0 41 = true := by
  have r0 : test 36 0 27 = true := by decide +kernel
  have r27 : test 36 27 11 = true := by decide +kernel
  have h38 : test 36 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 36 38 3 = true := by decide +kernel
  have h41 : test 36 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
