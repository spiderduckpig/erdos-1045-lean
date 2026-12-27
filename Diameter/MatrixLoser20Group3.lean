module

public import Diameter.MatrixLoser20Input
import Diameter.MatrixLoser20Group2

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good76 : good 76 = true := by decide +kernel

theorem checked76 : test 76 0 41 = true := by
  have r0 : test 76 0 27 = true := by decide +kernel
  have r27 : test 76 27 11 = true := by decide +kernel
  have h38 : test 76 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 76 38 3 = true := by decide +kernel
  have h41 : test 76 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good178 : good 178 = true := by decide +kernel

theorem checked178 : test 178 0 41 = true := by
  have r0 : test 178 0 27 = true := by decide +kernel
  have r27 : test 178 27 11 = true := by decide +kernel
  have h38 : test 178 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 178 38 3 = true := by decide +kernel
  have h41 : test 178 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good172 : good 172 = true := by decide +kernel

theorem checked172 : test 172 0 41 = true := by
  have r0 : test 172 0 27 = true := by decide +kernel
  have r27 : test 172 27 11 = true := by decide +kernel
  have h38 : test 172 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 172 38 3 = true := by decide +kernel
  have h41 : test 172 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
