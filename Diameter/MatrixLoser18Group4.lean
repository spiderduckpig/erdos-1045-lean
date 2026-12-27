module

public import Diameter.MatrixLoser18Input
import Diameter.BuildGroup0329

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good74 : good 74 = true := by decide +kernel

theorem checked74 : test 74 0 37 = true := by
  have r0 : test 74 0 27 = true := by
    have u0 : test 74 0 14 = true := by decide +kernel
    have u14 : test 74 14 7 = true := by decide +kernel
    have u21 : test 74 21 6 = true := by decide +kernel
    have v21 : test 74 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 74 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 74 27 10 = true := by
    have u27 : test 74 27 3 = true := by decide +kernel
    have u30 : test 74 30 4 = true := by decide +kernel
    have u34 : test 74 34 3 = true := by decide +kernel
    have v7 : test 74 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 74 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 74 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good38 : good 38 = true := by decide +kernel

theorem checked38 : test 38 0 37 = true := by
  have r0 : test 38 0 27 = true := by
    have u0 : test 38 0 14 = true := by decide +kernel
    have u14 : test 38 14 7 = true := by decide +kernel
    have u21 : test 38 21 6 = true := by decide +kernel
    have v21 : test 38 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 38 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 38 27 10 = true := by
    have u27 : test 38 27 3 = true := by decide +kernel
    have u30 : test 38 30 4 = true := by decide +kernel
    have u34 : test 38 34 3 = true := by decide +kernel
    have v7 : test 38 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 38 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 38 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good170 : good 170 = true := by decide +kernel

theorem checked170 : test 170 0 37 = true := by
  have r0 : test 170 0 27 = true := by
    have u0 : test 170 0 14 = true := by decide +kernel
    have u14 : test 170 14 7 = true := by decide +kernel
    have u21 : test 170 21 6 = true := by decide +kernel
    have v21 : test 170 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 170 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 170 27 10 = true := by
    have u27 : test 170 27 3 = true := by decide +kernel
    have u30 : test 170 30 4 = true := by decide +kernel
    have u34 : test 170 34 3 = true := by decide +kernel
    have v7 : test 170 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 170 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 170 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

end Erdos1045.SecantMatrix.Loser18
