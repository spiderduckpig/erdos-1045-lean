module

public import Diameter.MatrixLoser18Input
import Diameter.BuildGroup0325

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good36 : good 36 = true := by decide +kernel

theorem checked36 : test 36 0 37 = true := by
  have r0 : test 36 0 27 = true := by
    have u0 : test 36 0 14 = true := by decide +kernel
    have u14 : test 36 14 7 = true := by decide +kernel
    have u21 : test 36 21 6 = true := by decide +kernel
    have v21 : test 36 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 36 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 36 27 10 = true := by
    have u27 : test 36 27 3 = true := by decide +kernel
    have u30 : test 36 30 4 = true := by decide +kernel
    have u34 : test 36 34 3 = true := by decide +kernel
    have v7 : test 36 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 36 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 36 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good16 : good 16 = true := by decide +kernel

theorem checked16 : test 16 0 37 = true := by
  have r0 : test 16 0 27 = true := by
    have u0 : test 16 0 14 = true := by decide +kernel
    have u14 : test 16 14 7 = true := by decide +kernel
    have u21 : test 16 21 6 = true := by decide +kernel
    have v21 : test 16 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 16 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 16 27 10 = true := by
    have u27 : test 16 27 3 = true := by decide +kernel
    have u30 : test 16 30 4 = true := by decide +kernel
    have u34 : test 16 34 3 = true := by decide +kernel
    have v7 : test 16 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 16 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 16 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good42 : good 42 = true := by decide +kernel

theorem checked42 : test 42 0 37 = true := by
  have r0 : test 42 0 27 = true := by
    have u0 : test 42 0 14 = true := by decide +kernel
    have u14 : test 42 14 7 = true := by decide +kernel
    have u21 : test 42 21 6 = true := by decide +kernel
    have v21 : test 42 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 42 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 42 27 10 = true := by
    have u27 : test 42 27 3 = true := by decide +kernel
    have u30 : test 42 30 4 = true := by decide +kernel
    have u34 : test 42 34 3 = true := by decide +kernel
    have v7 : test 42 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 42 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 42 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

end Erdos1045.SecantMatrix.Loser18
