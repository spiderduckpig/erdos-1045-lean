module

public import Diameter.MatrixLoser24Input
import Diameter.MatrixLoser24Group0
import Diameter.BuildAfterMatrixRoot110Part3

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser24

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good184 : good 184 = true := by decide +kernel

theorem checked184 : test 184 0 49 = true := by
  have r0 : test 184 0 27 = true := by decide +kernel
  have r27 : test 184 27 11 = true := by decide +kernel
  have h38 : test 184 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 184 38 9 = true := by decide +kernel
  have h47 : test 184 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 184 47 2 = true := by decide +kernel
  have h49 : test 184 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 2) h47 r47
  exact h49

theorem good176 : good 176 = true := by decide +kernel

theorem checked176 : test 176 0 49 = true := by
  have r0 : test 176 0 27 = true := by decide +kernel
  have r27 : test 176 27 11 = true := by decide +kernel
  have h38 : test 176 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 176 38 9 = true := by decide +kernel
  have h47 : test 176 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 176 47 2 = true := by decide +kernel
  have h49 : test 176 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 2) h47 r47
  exact h49

theorem good96 : good 96 = true := by decide +kernel

theorem checked96 : test 96 0 49 = true := by
  have r0 : test 96 0 27 = true := by decide +kernel
  have r27 : test 96 27 11 = true := by decide +kernel
  have h38 : test 96 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 96 38 9 = true := by decide +kernel
  have h47 : test 96 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 96 47 2 = true := by decide +kernel
  have h49 : test 96 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 2) h47 r47
  exact h49

end Erdos1045.SecantMatrix.Loser24
