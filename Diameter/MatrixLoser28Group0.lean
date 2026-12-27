module

public import Diameter.MatrixLoser28Input
import Diameter.BuildAfterMatrixRoot118Part3

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser28

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good240 : good 240 = true := by decide +kernel

theorem checked240 : test 240 0 57 = true := by
  have r0 : test 240 0 27 = true := by decide +kernel
  have r27 : test 240 27 11 = true := by decide +kernel
  have h38 : test 240 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 240 38 9 = true := by decide +kernel
  have h47 : test 240 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 240 47 7 = true := by decide +kernel
  have h54 : test 240 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 7) h47 r47
  have r54 : test 240 54 3 = true := by decide +kernel
  have h57 : test 240 0 57 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 3) h54 r54
  exact h57

theorem good224 : good 224 = true := by decide +kernel

theorem checked224 : test 224 0 57 = true := by
  have r0 : test 224 0 27 = true := by decide +kernel
  have r27 : test 224 27 11 = true := by decide +kernel
  have h38 : test 224 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 224 38 9 = true := by decide +kernel
  have h47 : test 224 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 224 47 7 = true := by decide +kernel
  have h54 : test 224 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 7) h47 r47
  have r54 : test 224 54 3 = true := by decide +kernel
  have h57 : test 224 0 57 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 3) h54 r54
  exact h57

theorem good752 : good 752 = true := by decide +kernel

theorem checked752 : test 752 0 57 = true := by
  have r0 : test 752 0 27 = true := by decide +kernel
  have r27 : test 752 27 11 = true := by decide +kernel
  have h38 : test 752 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 752 38 9 = true := by decide +kernel
  have h47 : test 752 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 752 47 7 = true := by decide +kernel
  have h54 : test 752 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 7) h47 r47
  have r54 : test 752 54 3 = true := by decide +kernel
  have h57 : test 752 0 57 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 3) h54 r54
  exact h57

end Erdos1045.SecantMatrix.Loser28
