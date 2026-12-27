module

public import Diameter.MatrixLoser18Input
import Diameter.BuildGroup0310

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good10 : good 10 = true := by decide +kernel

theorem checked10 : test 10 0 37 = true := by
  have r0 : test 10 0 27 = true := by
    have u0 : test 10 0 14 = true := by decide +kernel
    have u14 : test 10 14 7 = true := by decide +kernel
    have u21 : test 10 21 6 = true := by decide +kernel
    have v21 : test 10 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 10 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 10 27 10 = true := by
    have u27 : test 10 27 3 = true := by decide +kernel
    have u30 : test 10 30 4 = true := by decide +kernel
    have u34 : test 10 34 3 = true := by decide +kernel
    have v7 : test 10 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 10 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 10 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good4 : good 4 = true := by decide +kernel

theorem checked4 : test 4 0 37 = true := by
  have r0 : test 4 0 27 = true := by
    have u0 : test 4 0 14 = true := by decide +kernel
    have u14 : test 4 14 7 = true := by decide +kernel
    have u21 : test 4 21 6 = true := by decide +kernel
    have v21 : test 4 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 4 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 4 27 10 = true := by
    have u27 : test 4 27 3 = true := by decide +kernel
    have u30 : test 4 30 4 = true := by decide +kernel
    have u34 : test 4 34 3 = true := by decide +kernel
    have v7 : test 4 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 4 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 4 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good2 : good 2 = true := by decide +kernel

theorem checked2 : test 2 0 37 = true := by
  have r0 : test 2 0 27 = true := by
    have u0 : test 2 0 14 = true := by decide +kernel
    have u14 : test 2 14 7 = true := by decide +kernel
    have u21 : test 2 21 6 = true := by decide +kernel
    have v21 : test 2 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 2 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 2 27 10 = true := by
    have u27 : test 2 27 3 = true := by decide +kernel
    have u30 : test 2 30 4 = true := by decide +kernel
    have u34 : test 2 34 3 = true := by decide +kernel
    have v7 : test 2 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 2 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 2 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

end Erdos1045.SecantMatrix.Loser18
