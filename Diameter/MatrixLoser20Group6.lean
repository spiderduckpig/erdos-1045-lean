module

public import Diameter.MatrixLoser20Input
import Diameter.BuildGroup0278

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good20 : good 20 = true := by decide +kernel

theorem checked20 : test 20 0 41 = true := by
  have r0 : test 20 0 27 = true := by
    have u0 : test 20 0 13 = true := by decide +kernel
    have u13 : test 20 13 8 = true := by decide +kernel
    have u21 : test 20 21 6 = true := by decide +kernel
    have v21 : test 20 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 20 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 20 27 11 = true := by
    have u27 : test 20 27 3 = true := by decide +kernel
    have u30 : test 20 30 4 = true := by decide +kernel
    have u34 : test 20 34 4 = true := by decide +kernel
    have v7 : test 20 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 20 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 20 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 20 38 3 = true := by decide +kernel
  have h41 : test 20 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good68 : good 68 = true := by decide +kernel

theorem checked68 : test 68 0 41 = true := by
  have r0 : test 68 0 27 = true := by
    have u0 : test 68 0 13 = true := by decide +kernel
    have u13 : test 68 13 8 = true := by decide +kernel
    have u21 : test 68 21 6 = true := by decide +kernel
    have v21 : test 68 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 68 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 68 27 11 = true := by
    have u27 : test 68 27 3 = true := by decide +kernel
    have u30 : test 68 30 4 = true := by decide +kernel
    have u34 : test 68 34 4 = true := by decide +kernel
    have v7 : test 68 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 68 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 68 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 68 38 3 = true := by decide +kernel
  have h41 : test 68 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good170 : good 170 = true := by decide +kernel

theorem checked170 : test 170 0 41 = true := by
  have r0 : test 170 0 27 = true := by
    have u0 : test 170 0 13 = true := by decide +kernel
    have u13 : test 170 13 8 = true := by decide +kernel
    have u21 : test 170 21 6 = true := by decide +kernel
    have v21 : test 170 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 170 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 170 27 11 = true := by
    have u27 : test 170 27 3 = true := by decide +kernel
    have u30 : test 170 30 4 = true := by decide +kernel
    have u34 : test 170 34 4 = true := by decide +kernel
    have v7 : test 170 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 170 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 170 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 170 38 3 = true := by decide +kernel
  have h41 : test 170 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
