module

public import Diameter.MatrixLoser20Input
import Diameter.MatrixLoser20Group5

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good20 : good 20 = true := by decide +kernel

theorem checked20 : test 20 0 41 = true := by
  have r0 : test 20 0 27 = true := by decide +kernel
  have r27 : test 20 27 11 = true := by decide +kernel
  have h38 : test 20 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 20 38 3 = true := by decide +kernel
  have h41 : test 20 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good68 : good 68 = true := by decide +kernel

theorem checked68 : test 68 0 41 = true := by
  have r0 : test 68 0 27 = true := by decide +kernel
  have r27 : test 68 27 11 = true := by decide +kernel
  have h38 : test 68 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 68 38 3 = true := by decide +kernel
  have h41 : test 68 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good170 : good 170 = true := by decide +kernel

theorem checked170 : test 170 0 41 = true := by
  have r0 : test 170 0 27 = true := by decide +kernel
  have r27 : test 170 27 11 = true := by decide +kernel
  have h38 : test 170 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 170 38 3 = true := by decide +kernel
  have h41 : test 170 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
