module

public import Diameter.MatrixLoser32Input
import Diameter.BuildGroup0232

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser32

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good960 : good 960 = true := by decide +kernel

theorem checked960 : test 960 0 65 = true := by
  have r0 : test 960 0 27 = true := by
    have u0 : test 960 0 10 = true := by decide +kernel
    have u10 : test 960 10 6 = true := by decide +kernel
    have u16 : test 960 16 6 = true := by decide +kernel
    have u22 : test 960 22 5 = true := by decide +kernel
    have v16 : test 960 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 960 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 960 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 960 27 11 = true := by
    have u27 : test 960 27 3 = true := by decide +kernel
    have u30 : test 960 30 4 = true := by decide +kernel
    have u34 : test 960 34 4 = true := by decide +kernel
    have v7 : test 960 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 960 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 960 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 960 38 9 = true := by
    have u38 : test 960 38 3 = true := by decide +kernel
    have u41 : test 960 41 3 = true := by decide +kernel
    have u44 : test 960 44 3 = true := by decide +kernel
    have v6 : test 960 38 6 = true :=
      Fixed.scan_join (a := 38) (b := 3) (c := 3) u38 u41
    have v9 : test 960 38 9 = true :=
      Fixed.scan_join (a := 38) (b := 6) (c := 3) v6 u44
    exact v9
  have h47 : test 960 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 960 47 7 = true := by
    have u47 : test 960 47 3 = true := by decide +kernel
    have u50 : test 960 50 2 = true := by decide +kernel
    have u52 : test 960 52 2 = true := by decide +kernel
    have v5 : test 960 47 5 = true :=
      Fixed.scan_join (a := 47) (b := 3) (c := 2) u47 u50
    have v7 : test 960 47 7 = true :=
      Fixed.scan_join (a := 47) (b := 5) (c := 2) v5 u52
    exact v7
  have h54 : test 960 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 7) h47 r47
  have r54 : test 960 54 6 = true := by
    have u54 : test 960 54 2 = true := by decide +kernel
    have u56 : test 960 56 2 = true := by decide +kernel
    have u58 : test 960 58 2 = true := by decide +kernel
    have v4 : test 960 54 4 = true :=
      Fixed.scan_join (a := 54) (b := 2) (c := 2) u54 u56
    have v6 : test 960 54 6 = true :=
      Fixed.scan_join (a := 54) (b := 4) (c := 2) v4 u58
    exact v6
  have h60 : test 960 0 60 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 6) h54 r54
  have r60 : test 960 60 5 = true := by
    have u60 : test 960 60 2 = true := by decide +kernel
    have u62 : test 960 62 2 = true := by decide +kernel
    have u64 : test 960 64 1 = true := by decide +kernel
    have v4 : test 960 60 4 = true :=
      Fixed.scan_join (a := 60) (b := 2) (c := 2) u60 u62
    have v5 : test 960 60 5 = true :=
      Fixed.scan_join (a := 60) (b := 4) (c := 1) v4 u64
    exact v5
  have h65 : test 960 0 65 = true :=
    Fixed.scan_join (a := 0) (b := 60) (c := 5) h60 r60
  exact h65

theorem good480 : good 480 = true := by decide +kernel

theorem checked480 : test 480 0 65 = true := by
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
  have r54 : test 480 54 6 = true := by
    have u54 : test 480 54 2 = true := by decide +kernel
    have u56 : test 480 56 2 = true := by decide +kernel
    have u58 : test 480 58 2 = true := by decide +kernel
    have v4 : test 480 54 4 = true :=
      Fixed.scan_join (a := 54) (b := 2) (c := 2) u54 u56
    have v6 : test 480 54 6 = true :=
      Fixed.scan_join (a := 54) (b := 4) (c := 2) v4 u58
    exact v6
  have h60 : test 480 0 60 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 6) h54 r54
  have r60 : test 480 60 5 = true := by
    have u60 : test 480 60 2 = true := by decide +kernel
    have u62 : test 480 62 2 = true := by decide +kernel
    have u64 : test 480 64 1 = true := by decide +kernel
    have v4 : test 480 60 4 = true :=
      Fixed.scan_join (a := 60) (b := 2) (c := 2) u60 u62
    have v5 : test 480 60 5 = true :=
      Fixed.scan_join (a := 60) (b := 4) (c := 1) v4 u64
    exact v5
  have h65 : test 480 0 65 = true :=
    Fixed.scan_join (a := 0) (b := 60) (c := 5) h60 r60
  exact h65

end Erdos1045.SecantMatrix.Loser32
