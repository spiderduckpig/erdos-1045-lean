module

public import Diameter.MatrixLoser24Input
import Diameter.BuildGroup0239

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser24

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good184 : good 184 = true := by decide +kernel

theorem checked184 : test 184 0 49 = true := by
  have r0 : test 184 0 27 = true := by
    have u0 : test 184 0 10 = true := by decide +kernel
    have u10 : test 184 10 6 = true := by decide +kernel
    have u16 : test 184 16 6 = true := by decide +kernel
    have u22 : test 184 22 5 = true := by decide +kernel
    have v16 : test 184 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 184 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 184 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 184 27 11 = true := by
    have u27 : test 184 27 3 = true := by decide +kernel
    have u30 : test 184 30 4 = true := by decide +kernel
    have u34 : test 184 34 4 = true := by decide +kernel
    have v7 : test 184 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 184 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 184 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 184 38 9 = true := by
    have u38 : test 184 38 4 = true := by decide +kernel
    have u42 : test 184 42 2 = true := by decide +kernel
    have u44 : test 184 44 3 = true := by decide +kernel
    have v6 : test 184 38 6 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 2) u38 u42
    have v9 : test 184 38 9 = true :=
      Fixed.scan_join (a := 38) (b := 6) (c := 3) v6 u44
    exact v9
  have h47 : test 184 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 184 47 2 = true := by decide +kernel
  have h49 : test 184 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 2) h47 r47
  exact h49

theorem good176 : good 176 = true := by decide +kernel

theorem checked176 : test 176 0 49 = true := by
  have r0 : test 176 0 27 = true := by
    have u0 : test 176 0 10 = true := by decide +kernel
    have u10 : test 176 10 6 = true := by decide +kernel
    have u16 : test 176 16 6 = true := by decide +kernel
    have u22 : test 176 22 5 = true := by decide +kernel
    have v16 : test 176 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 176 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 176 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 176 27 11 = true := by
    have u27 : test 176 27 3 = true := by decide +kernel
    have u30 : test 176 30 4 = true := by decide +kernel
    have u34 : test 176 34 4 = true := by decide +kernel
    have v7 : test 176 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 176 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 176 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 176 38 9 = true := by
    have u38 : test 176 38 4 = true := by decide +kernel
    have u42 : test 176 42 2 = true := by decide +kernel
    have u44 : test 176 44 3 = true := by decide +kernel
    have v6 : test 176 38 6 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 2) u38 u42
    have v9 : test 176 38 9 = true :=
      Fixed.scan_join (a := 38) (b := 6) (c := 3) v6 u44
    exact v9
  have h47 : test 176 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 176 47 2 = true := by decide +kernel
  have h49 : test 176 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 2) h47 r47
  exact h49

theorem good96 : good 96 = true := by decide +kernel

theorem checked96 : test 96 0 49 = true := by
  have r0 : test 96 0 27 = true := by
    have u0 : test 96 0 10 = true := by decide +kernel
    have u10 : test 96 10 6 = true := by decide +kernel
    have u16 : test 96 16 6 = true := by decide +kernel
    have u22 : test 96 22 5 = true := by decide +kernel
    have v16 : test 96 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 96 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 96 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 96 27 11 = true := by
    have u27 : test 96 27 3 = true := by decide +kernel
    have u30 : test 96 30 4 = true := by decide +kernel
    have u34 : test 96 34 4 = true := by decide +kernel
    have v7 : test 96 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 96 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 96 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 96 38 9 = true := by
    have u38 : test 96 38 4 = true := by decide +kernel
    have u42 : test 96 42 2 = true := by decide +kernel
    have u44 : test 96 44 3 = true := by decide +kernel
    have v6 : test 96 38 6 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 2) u38 u42
    have v9 : test 96 38 9 = true :=
      Fixed.scan_join (a := 38) (b := 6) (c := 3) v6 u44
    exact v9
  have h47 : test 96 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 96 47 2 = true := by decide +kernel
  have h49 : test 96 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 2) h47 r47
  exact h49

end Erdos1045.SecantMatrix.Loser24
