module

public import Diameter.MatrixLoser20Input
import Diameter.MatrixLoser20Group0

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good52 : good 52 = true := by decide +kernel

theorem checked52 : test 52 0 41 = true := by
  have r0 : test 52 0 27 = true := by decide +kernel
  have r27 : test 52 27 11 = true := by decide +kernel
  have h38 : test 52 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 52 38 3 = true := by decide +kernel
  have h41 : test 52 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good100 : good 100 = true := by decide +kernel

theorem checked100 : test 100 0 41 = true := by
  have r0 : test 100 0 27 = true := by decide +kernel
  have r27 : test 100 27 11 = true := by decide +kernel
  have h38 : test 100 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 100 38 3 = true := by decide +kernel
  have h41 : test 100 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good92 : good 92 = true := by decide +kernel

theorem checked92 : test 92 0 41 = true := by
  have r0 : test 92 0 27 = true := by decide +kernel
  have r27 : test 92 27 11 = true := by decide +kernel
  have h38 : test 92 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 92 38 3 = true := by decide +kernel
  have h41 : test 92 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
