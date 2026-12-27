module

public import Diameter.MatrixLoser26Input
import Diameter.BuildGroup0229

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser26

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good224 : good 224 = true := by decide +kernel

theorem checked224 : test 224 0 53 = true := by
  have r0 : test 224 0 27 = true := by
    have u0 : test 224 0 10 = true := by decide +kernel
    have u10 : test 224 10 6 = true := by decide +kernel
    have u16 : test 224 16 6 = true := by decide +kernel
    have u22 : test 224 22 5 = true := by decide +kernel
    have v16 : test 224 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 224 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 224 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 224 27 11 = true := by
    have u27 : test 224 27 3 = true := by decide +kernel
    have u30 : test 224 30 4 = true := by decide +kernel
    have u34 : test 224 34 4 = true := by decide +kernel
    have v7 : test 224 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 224 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 224 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 224 38 9 = true := by
    have u38 : test 224 38 3 = true := by decide +kernel
    have u41 : test 224 41 3 = true := by decide +kernel
    have u44 : test 224 44 3 = true := by decide +kernel
    have v6 : test 224 38 6 = true :=
      Fixed.scan_join (a := 38) (b := 3) (c := 3) u38 u41
    have v9 : test 224 38 9 = true :=
      Fixed.scan_join (a := 38) (b := 6) (c := 3) v6 u44
    exact v9
  have h47 : test 224 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 224 47 6 = true := by
    have u47 : test 224 47 3 = true := by decide +kernel
    have u50 : test 224 50 3 = true := by decide +kernel
    have v6 : test 224 47 6 = true :=
      Fixed.scan_join (a := 47) (b := 3) (c := 3) u47 u50
    exact v6
  have h53 : test 224 0 53 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 6) h47 r47
  exact h53

theorem good112 : good 112 = true := by decide +kernel

theorem checked112 : test 112 0 53 = true := by
  have r0 : test 112 0 27 = true := by
    have u0 : test 112 0 10 = true := by decide +kernel
    have u10 : test 112 10 6 = true := by decide +kernel
    have u16 : test 112 16 6 = true := by decide +kernel
    have u22 : test 112 22 5 = true := by decide +kernel
    have v16 : test 112 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 112 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 112 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 112 27 11 = true := by
    have u27 : test 112 27 3 = true := by decide +kernel
    have u30 : test 112 30 4 = true := by decide +kernel
    have u34 : test 112 34 4 = true := by decide +kernel
    have v7 : test 112 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 112 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 112 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 112 38 9 = true := by
    have u38 : test 112 38 3 = true := by decide +kernel
    have u41 : test 112 41 3 = true := by decide +kernel
    have u44 : test 112 44 3 = true := by decide +kernel
    have v6 : test 112 38 6 = true :=
      Fixed.scan_join (a := 38) (b := 3) (c := 3) u38 u41
    have v9 : test 112 38 9 = true :=
      Fixed.scan_join (a := 38) (b := 6) (c := 3) v6 u44
    exact v9
  have h47 : test 112 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 112 47 6 = true := by
    have u47 : test 112 47 3 = true := by decide +kernel
    have u50 : test 112 50 3 = true := by decide +kernel
    have v6 : test 112 47 6 = true :=
      Fixed.scan_join (a := 47) (b := 3) (c := 3) u47 u50
    exact v6
  have h53 : test 112 0 53 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 6) h47 r47
  exact h53

theorem good368 : good 368 = true := by decide +kernel

theorem checked368 : test 368 0 53 = true := by
  have r0 : test 368 0 27 = true := by
    have u0 : test 368 0 10 = true := by decide +kernel
    have u10 : test 368 10 6 = true := by decide +kernel
    have u16 : test 368 16 6 = true := by decide +kernel
    have u22 : test 368 22 5 = true := by decide +kernel
    have v16 : test 368 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 368 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 368 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 368 27 11 = true := by
    have u27 : test 368 27 3 = true := by decide +kernel
    have u30 : test 368 30 4 = true := by decide +kernel
    have u34 : test 368 34 4 = true := by decide +kernel
    have v7 : test 368 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 368 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 368 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 368 38 9 = true := by
    have u38 : test 368 38 3 = true := by decide +kernel
    have u41 : test 368 41 3 = true := by decide +kernel
    have u44 : test 368 44 3 = true := by decide +kernel
    have v6 : test 368 38 6 = true :=
      Fixed.scan_join (a := 38) (b := 3) (c := 3) u38 u41
    have v9 : test 368 38 9 = true :=
      Fixed.scan_join (a := 38) (b := 6) (c := 3) v6 u44
    exact v9
  have h47 : test 368 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 368 47 6 = true := by
    have u47 : test 368 47 3 = true := by decide +kernel
    have u50 : test 368 50 3 = true := by decide +kernel
    have v6 : test 368 47 6 = true :=
      Fixed.scan_join (a := 47) (b := 3) (c := 3) u47 u50
    exact v6
  have h53 : test 368 0 53 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 6) h47 r47
  exact h53

end Erdos1045.SecantMatrix.Loser26
