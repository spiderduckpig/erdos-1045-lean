module

public import Diameter.MatrixLoser30Input
import Diameter.BuildAfterMatrixRoot122Part3

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser30

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good480 : good 480 = true := by decide +kernel

theorem checked480 : test 480 0 61 = true := by
  have r0 : test 480 0 27 = true := by decide +kernel
  have r27 : test 480 27 11 = true := by decide +kernel
  have h38 : test 480 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 480 38 9 = true := by decide +kernel
  have h47 : test 480 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 480 47 7 = true := by decide +kernel
  have h54 : test 480 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 7) h47 r47
  have r54 : test 480 54 7 = true := by decide +kernel
  have h61 : test 480 0 61 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 7) h54 r54
  exact h61

theorem good240 : good 240 = true := by decide +kernel

theorem checked240 : test 240 0 61 = true := by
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
  have r54 : test 240 54 7 = true := by decide +kernel
  have h61 : test 240 0 61 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 7) h54 r54
  exact h61

end Erdos1045.SecantMatrix.Loser30
