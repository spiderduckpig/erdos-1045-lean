module

public import Diameter.MatrixLoser24Input
import Diameter.BuildAfterMatrixRoot110Part1

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser24

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good112 : good 112 = true := by decide +kernel

theorem checked112 : test 112 0 49 = true := by
  have r0 : test 112 0 27 = true := by decide +kernel
  have r27 : test 112 27 11 = true := by decide +kernel
  have h38 : test 112 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 112 38 9 = true := by decide +kernel
  have h47 : test 112 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 112 47 2 = true := by decide +kernel
  have h49 : test 112 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 2) h47 r47
  exact h49

theorem good232 : good 232 = true := by decide +kernel

theorem checked232 : test 232 0 49 = true := by
  have r0 : test 232 0 27 = true := by decide +kernel
  have r27 : test 232 27 11 = true := by decide +kernel
  have h38 : test 232 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 232 38 9 = true := by decide +kernel
  have h47 : test 232 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 232 47 2 = true := by decide +kernel
  have h49 : test 232 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 2) h47 r47
  exact h49

theorem good56 : good 56 = true := by decide +kernel

theorem checked56 : test 56 0 49 = true := by
  have r0 : test 56 0 27 = true := by decide +kernel
  have r27 : test 56 27 11 = true := by decide +kernel
  have h38 : test 56 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 56 38 9 = true := by decide +kernel
  have h47 : test 56 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 56 47 2 = true := by decide +kernel
  have h49 : test 56 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 2) h47 r47
  exact h49

end Erdos1045.SecantMatrix.Loser24
