module

public import Diameter.MatrixLoser30Input
import Diameter.BuildGroup0235

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser30

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good480 : good 480 = true := by decide +kernel

theorem checked480 : test 480 0 61 = true := by
  have r0 : test 480 0 27 = true := by
    have u0 : test 480 0 10 = true := by decide +kernel
    have u10 : test 480 10 6 = true := by decide +kernel
    have u16 : test 480 16 6 = true := by decide +kernel
    have u22 : test 480 22 5 = true := by decide +kernel
    have v16 : test 480 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 480 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 480 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 480 27 11 = true := by
    have u27 : test 480 27 3 = true := by decide +kernel
    have u30 : test 480 30 4 = true := by decide +kernel
    have u34 : test 480 34 4 = true := by decide +kernel
    have v7 : test 480 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 480 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 480 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 480 38 9 = true := by
    have u38 : test 480 38 3 = true := by decide +kernel
    have u41 : test 480 41 3 = true := by decide +kernel
    have u44 : test 480 44 3 = true := by decide +kernel
    have v6 : test 480 38 6 = true :=
      Fixed.scan_join (a := 38) (b := 3) (c := 3) u38 u41
    have v9 : test 480 38 9 = true :=
      Fixed.scan_join (a := 38) (b := 6) (c := 3) v6 u44
    exact v9
  have h47 : test 480 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 480 47 7 = true := by
    have u47 : test 480 47 3 = true := by decide +kernel
    have u50 : test 480 50 2 = true := by decide +kernel
    have u52 : test 480 52 2 = true := by decide +kernel
    have v5 : test 480 47 5 = true :=
      Fixed.scan_join (a := 47) (b := 3) (c := 2) u47 u50
    have v7 : test 480 47 7 = true :=
      Fixed.scan_join (a := 47) (b := 5) (c := 2) v5 u52
    exact v7
  have h54 : test 480 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 7) h47 r47
  have r54 : test 480 54 7 = true := by
    have u54 : test 480 54 3 = true := by decide +kernel
    have u57 : test 480 57 2 = true := by decide +kernel
    have u59 : test 480 59 2 = true := by decide +kernel
    have v5 : test 480 54 5 = true :=
      Fixed.scan_join (a := 54) (b := 3) (c := 2) u54 u57
    have v7 : test 480 54 7 = true :=
      Fixed.scan_join (a := 54) (b := 5) (c := 2) v5 u59
    exact v7
  have h61 : test 480 0 61 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 7) h54 r54
  exact h61

theorem good240 : good 240 = true := by decide +kernel

theorem checked240 : test 240 0 61 = true := by
  have r0 : test 240 0 27 = true := by
    have u0 : test 240 0 10 = true := by decide +kernel
    have u10 : test 240 10 6 = true := by decide +kernel
    have u16 : test 240 16 6 = true := by decide +kernel
    have u22 : test 240 22 5 = true := by decide +kernel
    have v16 : test 240 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 240 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 240 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 240 27 11 = true := by
    have u27 : test 240 27 3 = true := by decide +kernel
    have u30 : test 240 30 4 = true := by decide +kernel
    have u34 : test 240 34 4 = true := by decide +kernel
    have v7 : test 240 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 240 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 240 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 240 38 9 = true := by
    have u38 : test 240 38 3 = true := by decide +kernel
    have u41 : test 240 41 3 = true := by decide +kernel
    have u44 : test 240 44 3 = true := by decide +kernel
    have v6 : test 240 38 6 = true :=
      Fixed.scan_join (a := 38) (b := 3) (c := 3) u38 u41
    have v9 : test 240 38 9 = true :=
      Fixed.scan_join (a := 38) (b := 6) (c := 3) v6 u44
    exact v9
  have h47 : test 240 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 240 47 7 = true := by
    have u47 : test 240 47 3 = true := by decide +kernel
    have u50 : test 240 50 2 = true := by decide +kernel
    have u52 : test 240 52 2 = true := by decide +kernel
    have v5 : test 240 47 5 = true :=
      Fixed.scan_join (a := 47) (b := 3) (c := 2) u47 u50
    have v7 : test 240 47 7 = true :=
      Fixed.scan_join (a := 47) (b := 5) (c := 2) v5 u52
    exact v7
  have h54 : test 240 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 7) h47 r47
  have r54 : test 240 54 7 = true := by
    have u54 : test 240 54 3 = true := by decide +kernel
    have u57 : test 240 57 2 = true := by decide +kernel
    have u59 : test 240 59 2 = true := by decide +kernel
    have v5 : test 240 54 5 = true :=
      Fixed.scan_join (a := 54) (b := 3) (c := 2) u54 u57
    have v7 : test 240 54 7 = true :=
      Fixed.scan_join (a := 54) (b := 5) (c := 2) v5 u59
    exact v7
  have h61 : test 240 0 61 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 7) h54 r54
  exact h61

end Erdos1045.SecantMatrix.Loser30
