module

public import Diameter.MatrixLoser20Input
import Diameter.MatrixLoser20Group8

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good8 : good 8 = true := by decide +kernel

theorem checked8 : test 8 0 41 = true := by
  have r0 : test 8 0 27 = true := by decide +kernel
  have r27 : test 8 27 11 = true := by decide +kernel
  have h38 : test 8 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 8 38 3 = true := by decide +kernel
  have h41 : test 8 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good18 : good 18 = true := by decide +kernel

theorem checked18 : test 18 0 41 = true := by
  have r0 : test 18 0 27 = true := by decide +kernel
  have r27 : test 18 27 11 = true := by decide +kernel
  have h38 : test 18 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 18 38 3 = true := by decide +kernel
  have h41 : test 18 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good10 : good 10 = true := by decide +kernel

theorem checked10 : test 10 0 41 = true := by
  have r0 : test 10 0 27 = true := by decide +kernel
  have r27 : test 10 27 11 = true := by decide +kernel
  have h38 : test 10 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 10 38 3 = true := by decide +kernel
  have h41 : test 10 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
