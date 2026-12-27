module

public import Diameter.MatrixLoser20Input
import Diameter.MatrixLoser20Group7

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good42 : good 42 = true := by decide +kernel

theorem checked42 : test 42 0 41 = true := by
  have r0 : test 42 0 27 = true := by decide +kernel
  have r27 : test 42 27 11 = true := by decide +kernel
  have h38 : test 42 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 42 38 3 = true := by decide +kernel
  have h41 : test 42 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good38 : good 38 = true := by decide +kernel

theorem checked38 : test 38 0 41 = true := by
  have r0 : test 38 0 27 = true := by decide +kernel
  have r27 : test 38 27 11 = true := by decide +kernel
  have h38 : test 38 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 38 38 3 = true := by decide +kernel
  have h41 : test 38 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good34 : good 34 = true := by decide +kernel

theorem checked34 : test 34 0 41 = true := by
  have r0 : test 34 0 27 = true := by decide +kernel
  have r27 : test 34 27 11 = true := by decide +kernel
  have h38 : test 34 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 34 38 3 = true := by decide +kernel
  have h41 : test 34 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
