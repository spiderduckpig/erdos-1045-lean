module

public import Diameter.MatrixLoser22Input
import Diameter.MatrixLoser22Group1

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser22

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good92 : good 92 = true := by decide +kernel

theorem checked92 : test 92 0 45 = true := by
  have r0 : test 92 0 27 = true := by decide +kernel
  have r27 : test 92 27 11 = true := by decide +kernel
  have h38 : test 92 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 92 38 7 = true := by decide +kernel
  have h45 : test 92 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good52 : good 52 = true := by decide +kernel

theorem checked52 : test 52 0 45 = true := by
  have r0 : test 52 0 27 = true := by decide +kernel
  have r27 : test 52 27 11 = true := by decide +kernel
  have h38 : test 52 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 52 38 7 = true := by decide +kernel
  have h45 : test 52 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good24 : good 24 = true := by decide +kernel

theorem checked24 : test 24 0 45 = true := by
  have r0 : test 24 0 27 = true := by decide +kernel
  have r27 : test 24 27 11 = true := by decide +kernel
  have h38 : test 24 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 24 38 7 = true := by decide +kernel
  have h45 : test 24 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

end Erdos1045.SecantMatrix.Loser22
