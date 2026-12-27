module

public import Diameter.MatrixLoser20Input
import Diameter.MatrixLoser20Group10

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good204 : good 204 = true := by decide +kernel

theorem checked204 : test 204 0 41 = true := by
  have r0 : test 204 0 27 = true := by decide +kernel
  have r27 : test 204 27 11 = true := by decide +kernel
  have h38 : test 204 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 204 38 3 = true := by decide +kernel
  have h41 : test 204 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good44 : good 44 = true := by decide +kernel

theorem checked44 : test 44 0 41 = true := by
  have r0 : test 44 0 27 = true := by decide +kernel
  have r27 : test 44 27 11 = true := by decide +kernel
  have h38 : test 44 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 44 38 3 = true := by decide +kernel
  have h41 : test 44 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good40 : good 40 = true := by decide +kernel

theorem checked40 : test 40 0 41 = true := by
  have r0 : test 40 0 27 = true := by decide +kernel
  have r27 : test 40 27 11 = true := by decide +kernel
  have h38 : test 40 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 40 38 3 = true := by decide +kernel
  have h41 : test 40 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
