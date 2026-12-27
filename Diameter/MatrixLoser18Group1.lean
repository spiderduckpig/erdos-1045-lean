module

public import Diameter.MatrixLoser18Input
import Diameter.BuildGroup0329

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good76 : good 76 = true := by decide +kernel

theorem checked76 : test 76 0 37 = true := by
  have r0 : test 76 0 27 = true := by
    have u0 : test 76 0 14 = true := by decide +kernel
    have u14 : test 76 14 7 = true := by decide +kernel
    have u21 : test 76 21 6 = true := by decide +kernel
    have v21 : test 76 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 76 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 76 27 10 = true := by
    have u27 : test 76 27 3 = true := by decide +kernel
    have u30 : test 76 30 4 = true := by decide +kernel
    have u34 : test 76 34 3 = true := by decide +kernel
    have v7 : test 76 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 76 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 76 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good40 : good 40 = true := by decide +kernel

theorem checked40 : test 40 0 37 = true := by
  have r0 : test 40 0 27 = true := by
    have u0 : test 40 0 14 = true := by decide +kernel
    have u14 : test 40 14 7 = true := by decide +kernel
    have u21 : test 40 21 6 = true := by decide +kernel
    have v21 : test 40 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 40 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 40 27 10 = true := by
    have u27 : test 40 27 3 = true := by decide +kernel
    have u30 : test 40 30 4 = true := by decide +kernel
    have u34 : test 40 34 3 = true := by decide +kernel
    have v7 : test 40 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 40 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 40 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good12 : good 12 = true := by decide +kernel

theorem checked12 : test 12 0 37 = true := by
  have r0 : test 12 0 27 = true := by
    have u0 : test 12 0 14 = true := by decide +kernel
    have u14 : test 12 14 7 = true := by decide +kernel
    have u21 : test 12 21 6 = true := by decide +kernel
    have v21 : test 12 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 12 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 12 27 10 = true := by
    have u27 : test 12 27 3 = true := by decide +kernel
    have u30 : test 12 30 4 = true := by decide +kernel
    have u34 : test 12 34 3 = true := by decide +kernel
    have v7 : test 12 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 12 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 12 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

end Erdos1045.SecantMatrix.Loser18
