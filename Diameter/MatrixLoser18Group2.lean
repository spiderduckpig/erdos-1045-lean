module

public import Diameter.MatrixLoser18Input
import Diameter.BuildGroup0325

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good84 : good 84 = true := by decide +kernel

theorem checked84 : test 84 0 37 = true := by
  have r0 : test 84 0 27 = true := by
    have u0 : test 84 0 14 = true := by decide +kernel
    have u14 : test 84 14 7 = true := by decide +kernel
    have u21 : test 84 21 6 = true := by decide +kernel
    have v21 : test 84 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 84 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 84 27 10 = true := by
    have u27 : test 84 27 3 = true := by decide +kernel
    have u30 : test 84 30 4 = true := by decide +kernel
    have u34 : test 84 34 3 = true := by decide +kernel
    have v7 : test 84 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 84 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 84 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good20 : good 20 = true := by decide +kernel

theorem checked20 : test 20 0 37 = true := by
  have r0 : test 20 0 27 = true := by
    have u0 : test 20 0 14 = true := by decide +kernel
    have u14 : test 20 14 7 = true := by decide +kernel
    have u21 : test 20 21 6 = true := by decide +kernel
    have v21 : test 20 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 20 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 20 27 10 = true := by
    have u27 : test 20 27 3 = true := by decide +kernel
    have u30 : test 20 30 4 = true := by decide +kernel
    have u34 : test 20 34 3 = true := by decide +kernel
    have v7 : test 20 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 20 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 20 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good82 : good 82 = true := by decide +kernel

theorem checked82 : test 82 0 37 = true := by
  have r0 : test 82 0 27 = true := by
    have u0 : test 82 0 14 = true := by decide +kernel
    have u14 : test 82 14 7 = true := by decide +kernel
    have u21 : test 82 21 6 = true := by decide +kernel
    have v21 : test 82 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 82 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 82 27 10 = true := by
    have u27 : test 82 27 3 = true := by decide +kernel
    have u30 : test 82 30 4 = true := by decide +kernel
    have u34 : test 82 34 3 = true := by decide +kernel
    have v7 : test 82 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 82 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 82 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

end Erdos1045.SecantMatrix.Loser18
