module

public import Diameter.MatrixLoser24Input
import Diameter.BuildGroup0302

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser24

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good104 : good 104 = true := by decide +kernel

theorem checked104 : test 104 0 49 = true := by
  have r0 : test 104 0 27 = true := by
    have u0 : test 104 0 10 = true := by decide +kernel
    have u10 : test 104 10 6 = true := by decide +kernel
    have u16 : test 104 16 6 = true := by decide +kernel
    have u22 : test 104 22 5 = true := by decide +kernel
    have v16 : test 104 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 104 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 104 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 104 27 11 = true := by
    have u27 : test 104 27 3 = true := by decide +kernel
    have u30 : test 104 30 4 = true := by decide +kernel
    have u34 : test 104 34 4 = true := by decide +kernel
    have v7 : test 104 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 104 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 104 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 104 38 9 = true := by
    have u38 : test 104 38 4 = true := by decide +kernel
    have u42 : test 104 42 2 = true := by decide +kernel
    have u44 : test 104 44 3 = true := by decide +kernel
    have v6 : test 104 38 6 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 2) u38 u42
    have v9 : test 104 38 9 = true :=
      Fixed.scan_join (a := 38) (b := 6) (c := 3) v6 u44
    exact v9
  have h47 : test 104 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 104 47 2 = true := by decide +kernel
  have h49 : test 104 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 2) h47 r47
  exact h49

theorem good48 : good 48 = true := by decide +kernel

theorem checked48 : test 48 0 49 = true := by
  have r0 : test 48 0 27 = true := by
    have u0 : test 48 0 10 = true := by decide +kernel
    have u10 : test 48 10 6 = true := by decide +kernel
    have u16 : test 48 16 6 = true := by decide +kernel
    have u22 : test 48 22 5 = true := by decide +kernel
    have v16 : test 48 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 48 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 48 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 48 27 11 = true := by
    have u27 : test 48 27 3 = true := by decide +kernel
    have u30 : test 48 30 4 = true := by decide +kernel
    have u34 : test 48 34 4 = true := by decide +kernel
    have v7 : test 48 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 48 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 48 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 48 38 9 = true := by
    have u38 : test 48 38 4 = true := by decide +kernel
    have u42 : test 48 42 2 = true := by decide +kernel
    have u44 : test 48 44 3 = true := by decide +kernel
    have v6 : test 48 38 6 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 2) u38 u42
    have v9 : test 48 38 9 = true :=
      Fixed.scan_join (a := 38) (b := 6) (c := 3) v6 u44
    exact v9
  have h47 : test 48 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 48 47 2 = true := by decide +kernel
  have h49 : test 48 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 2) h47 r47
  exact h49

end Erdos1045.SecantMatrix.Loser24
