module

public import Diameter.MatrixLoser18Input
import Diameter.BuildGroup0335

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good34 : good 34 = true := by decide +kernel

theorem checked34 : test 34 0 37 = true := by
  have r0 : test 34 0 27 = true := by
    have u0 : test 34 0 14 = true := by decide +kernel
    have u14 : test 34 14 7 = true := by decide +kernel
    have u21 : test 34 21 6 = true := by decide +kernel
    have v21 : test 34 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 34 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 34 27 10 = true := by
    have u27 : test 34 27 3 = true := by decide +kernel
    have u30 : test 34 30 4 = true := by decide +kernel
    have u34 : test 34 34 3 = true := by decide +kernel
    have v7 : test 34 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 34 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 34 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good8 : good 8 = true := by decide +kernel

theorem checked8 : test 8 0 37 = true := by
  have r0 : test 8 0 27 = true := by
    have u0 : test 8 0 14 = true := by decide +kernel
    have u14 : test 8 14 7 = true := by decide +kernel
    have u21 : test 8 21 6 = true := by decide +kernel
    have v21 : test 8 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 8 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 8 27 10 = true := by
    have u27 : test 8 27 3 = true := by decide +kernel
    have u30 : test 8 30 4 = true := by decide +kernel
    have u34 : test 8 34 3 = true := by decide +kernel
    have v7 : test 8 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 8 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 8 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good18 : good 18 = true := by decide +kernel

theorem checked18 : test 18 0 37 = true := by
  have r0 : test 18 0 27 = true := by
    have u0 : test 18 0 14 = true := by decide +kernel
    have u14 : test 18 14 7 = true := by decide +kernel
    have u21 : test 18 21 6 = true := by decide +kernel
    have v21 : test 18 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 18 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 18 27 10 = true := by
    have u27 : test 18 27 3 = true := by decide +kernel
    have u30 : test 18 30 4 = true := by decide +kernel
    have u34 : test 18 34 3 = true := by decide +kernel
    have v7 : test 18 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 18 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 18 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

end Erdos1045.SecantMatrix.Loser18
