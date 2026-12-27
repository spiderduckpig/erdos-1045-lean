module

public import Diameter.MatrixLoser20Input
import Diameter.MatrixLoser20Group1

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good4 : good 4 = true := by decide +kernel

theorem checked4 : test 4 0 41 = true := by
  have r0 : test 4 0 27 = true := by decide +kernel
  have r27 : test 4 27 11 = true := by decide +kernel
  have h38 : test 4 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 4 38 3 = true := by decide +kernel
  have h41 : test 4 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good2 : good 2 = true := by decide +kernel

theorem checked2 : test 2 0 41 = true := by
  have r0 : test 2 0 27 = true := by decide +kernel
  have r27 : test 2 27 11 = true := by decide +kernel
  have h38 : test 2 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 2 38 3 = true := by decide +kernel
  have h41 : test 2 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good0 : good 0 = true := by decide +kernel

theorem checked0 : test 0 0 41 = true := by
  have r0 : test 0 0 27 = true := by decide +kernel
  have r27 : test 0 27 11 = true := by decide +kernel
  have h38 : test 0 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 0 38 3 = true := by decide +kernel
  have h41 : test 0 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
