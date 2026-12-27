module

public import Diameter.MatrixLoser18Input
import Diameter.BuildGroup0333

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good24 : good 24 = true := by decide +kernel

theorem checked24 : test 24 0 37 = true := by
  have r0 : test 24 0 27 = true := by
    have u0 : test 24 0 14 = true := by decide +kernel
    have u14 : test 24 14 7 = true := by decide +kernel
    have u21 : test 24 21 6 = true := by decide +kernel
    have v21 : test 24 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 24 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 24 27 10 = true := by
    have u27 : test 24 27 3 = true := by decide +kernel
    have u30 : test 24 30 4 = true := by decide +kernel
    have u34 : test 24 34 3 = true := by decide +kernel
    have v7 : test 24 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 24 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 24 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good52 : good 52 = true := by decide +kernel

theorem checked52 : test 52 0 37 = true := by
  have r0 : test 52 0 27 = true := by
    have u0 : test 52 0 14 = true := by decide +kernel
    have u14 : test 52 14 7 = true := by decide +kernel
    have u21 : test 52 21 6 = true := by decide +kernel
    have v21 : test 52 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 52 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 52 27 10 = true := by
    have u27 : test 52 27 3 = true := by decide +kernel
    have u30 : test 52 30 4 = true := by decide +kernel
    have u34 : test 52 34 3 = true := by decide +kernel
    have v7 : test 52 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 52 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 52 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

theorem good44 : good 44 = true := by decide +kernel

theorem checked44 : test 44 0 37 = true := by
  have r0 : test 44 0 27 = true := by
    have u0 : test 44 0 14 = true := by decide +kernel
    have u14 : test 44 14 7 = true := by decide +kernel
    have u21 : test 44 21 6 = true := by decide +kernel
    have v21 : test 44 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 7) u0 u14
    have v27 : test 44 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 44 27 10 = true := by
    have u27 : test 44 27 3 = true := by decide +kernel
    have u30 : test 44 30 4 = true := by decide +kernel
    have u34 : test 44 34 3 = true := by decide +kernel
    have v7 : test 44 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v10 : test 44 27 10 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 3) v7 u34
    exact v10
  have h37 : test 44 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

end Erdos1045.SecantMatrix.Loser18
