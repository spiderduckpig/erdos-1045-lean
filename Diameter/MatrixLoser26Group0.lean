module

public import Diameter.MatrixLoser26Input
import Diameter.BuildAfterMatrixRoot114Part3

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser26

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good224 : good 224 = true := by decide +kernel

theorem checked224 : test 224 0 53 = true := by
  have r0 : test 224 0 27 = true := by decide +kernel
  have r27 : test 224 27 11 = true := by decide +kernel
  have h38 : test 224 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 224 38 9 = true := by decide +kernel
  have h47 : test 224 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 224 47 6 = true := by decide +kernel
  have h53 : test 224 0 53 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 6) h47 r47
  exact h53

theorem good112 : good 112 = true := by decide +kernel

theorem checked112 : test 112 0 53 = true := by
  have r0 : test 112 0 27 = true := by decide +kernel
  have r27 : test 112 27 11 = true := by decide +kernel
  have h38 : test 112 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 112 38 9 = true := by decide +kernel
  have h47 : test 112 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 112 47 6 = true := by decide +kernel
  have h53 : test 112 0 53 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 6) h47 r47
  exact h53

theorem good368 : good 368 = true := by decide +kernel

theorem checked368 : test 368 0 53 = true := by
  have r0 : test 368 0 27 = true := by decide +kernel
  have r27 : test 368 27 11 = true := by decide +kernel
  have h38 : test 368 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 368 38 9 = true := by decide +kernel
  have h47 : test 368 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 368 47 6 = true := by decide +kernel
  have h53 : test 368 0 53 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 6) h47 r47
  exact h53

end Erdos1045.SecantMatrix.Loser26
