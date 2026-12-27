module

public import Diameter.MatrixLoser32Input
import Diameter.BuildAfterMatrixRoot126Part1

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser32

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good960 : good 960 = true := by decide +kernel

theorem checked960 : test 960 0 65 = true := by
  have r0 : test 960 0 27 = true := by decide +kernel
  have r27 : test 960 27 11 = true := by decide +kernel
  have h38 : test 960 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 960 38 9 = true := by decide +kernel
  have h47 : test 960 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 960 47 7 = true := by decide +kernel
  have h54 : test 960 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 7) h47 r47
  have r54 : test 960 54 6 = true := by decide +kernel
  have h60 : test 960 0 60 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 6) h54 r54
  have r60 : test 960 60 5 = true := by decide +kernel
  have h65 : test 960 0 65 = true :=
    Fixed.scan_join (a := 0) (b := 60) (c := 5) h60 r60
  exact h65

theorem good480 : good 480 = true := by decide +kernel

theorem checked480 : test 480 0 65 = true := by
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
  have r54 : test 480 54 6 = true := by decide +kernel
  have h60 : test 480 0 60 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 6) h54 r54
  have r60 : test 480 60 5 = true := by decide +kernel
  have h65 : test 480 0 65 = true :=
    Fixed.scan_join (a := 0) (b := 60) (c := 5) h60 r60
  exact h65

end Erdos1045.SecantMatrix.Loser32
