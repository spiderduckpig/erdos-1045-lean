module

public import Diameter.MatrixLoser24Input
import Diameter.BuildGroup0234

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser24

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good112 : good 112 = true := by decide +kernel

theorem checked112 : test 112 0 49 = true := by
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
    have u38 : test 112 38 4 = true := by decide +kernel
    have u42 : test 112 42 2 = true := by decide +kernel
    have u44 : test 112 44 3 = true := by decide +kernel
    have v6 : test 112 38 6 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 2) u38 u42
    have v9 : test 112 38 9 = true :=
      Fixed.scan_join (a := 38) (b := 6) (c := 3) v6 u44
    exact v9
  have h47 : test 112 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 112 47 2 = true := by decide +kernel
  have h49 : test 112 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 2) h47 r47
  exact h49

theorem good232 : good 232 = true := by decide +kernel

theorem checked232 : test 232 0 49 = true := by
  have r0 : test 232 0 27 = true := by
    have u0 : test 232 0 10 = true := by decide +kernel
    have u10 : test 232 10 6 = true := by decide +kernel
    have u16 : test 232 16 6 = true := by decide +kernel
    have u22 : test 232 22 5 = true := by decide +kernel
    have v16 : test 232 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 232 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 232 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 232 27 11 = true := by
    have u27 : test 232 27 3 = true := by decide +kernel
    have u30 : test 232 30 4 = true := by decide +kernel
    have u34 : test 232 34 4 = true := by decide +kernel
    have v7 : test 232 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 232 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 232 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 232 38 9 = true := by
    have u38 : test 232 38 4 = true := by decide +kernel
    have u42 : test 232 42 2 = true := by decide +kernel
    have u44 : test 232 44 3 = true := by decide +kernel
    have v6 : test 232 38 6 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 2) u38 u42
    have v9 : test 232 38 9 = true :=
      Fixed.scan_join (a := 38) (b := 6) (c := 3) v6 u44
    exact v9
  have h47 : test 232 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 232 47 2 = true := by decide +kernel
  have h49 : test 232 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 2) h47 r47
  exact h49

theorem good56 : good 56 = true := by decide +kernel

theorem checked56 : test 56 0 49 = true := by
  have r0 : test 56 0 27 = true := by
    have u0 : test 56 0 10 = true := by decide +kernel
    have u10 : test 56 10 6 = true := by decide +kernel
    have u16 : test 56 16 6 = true := by decide +kernel
    have u22 : test 56 22 5 = true := by decide +kernel
    have v16 : test 56 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 56 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 56 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 56 27 11 = true := by
    have u27 : test 56 27 3 = true := by decide +kernel
    have u30 : test 56 30 4 = true := by decide +kernel
    have u34 : test 56 34 4 = true := by decide +kernel
    have v7 : test 56 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 56 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 56 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 56 38 9 = true := by
    have u38 : test 56 38 4 = true := by decide +kernel
    have u42 : test 56 42 2 = true := by decide +kernel
    have u44 : test 56 44 3 = true := by decide +kernel
    have v6 : test 56 38 6 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 2) u38 u42
    have v9 : test 56 38 9 = true :=
      Fixed.scan_join (a := 38) (b := 6) (c := 3) v6 u44
    exact v9
  have h47 : test 56 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 56 47 2 = true := by decide +kernel
  have h49 : test 56 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 2) h47 r47
  exact h49

end Erdos1045.SecantMatrix.Loser24
