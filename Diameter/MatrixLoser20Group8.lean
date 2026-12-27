module

public import Diameter.MatrixLoser20Input
import Diameter.BuildGroup0282

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good42 : good 42 = true := by decide +kernel

theorem checked42 : test 42 0 41 = true := by
  have r0 : test 42 0 27 = true := by
    have u0 : test 42 0 13 = true := by decide +kernel
    have u13 : test 42 13 8 = true := by decide +kernel
    have u21 : test 42 21 6 = true := by decide +kernel
    have v21 : test 42 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 42 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 42 27 11 = true := by
    have u27 : test 42 27 3 = true := by decide +kernel
    have u30 : test 42 30 4 = true := by decide +kernel
    have u34 : test 42 34 4 = true := by decide +kernel
    have v7 : test 42 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 42 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 42 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 42 38 3 = true := by decide +kernel
  have h41 : test 42 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good38 : good 38 = true := by decide +kernel

theorem checked38 : test 38 0 41 = true := by
  have r0 : test 38 0 27 = true := by
    have u0 : test 38 0 13 = true := by decide +kernel
    have u13 : test 38 13 8 = true := by decide +kernel
    have u21 : test 38 21 6 = true := by decide +kernel
    have v21 : test 38 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 38 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 38 27 11 = true := by
    have u27 : test 38 27 3 = true := by decide +kernel
    have u30 : test 38 30 4 = true := by decide +kernel
    have u34 : test 38 34 4 = true := by decide +kernel
    have v7 : test 38 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 38 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 38 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 38 38 3 = true := by decide +kernel
  have h41 : test 38 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good34 : good 34 = true := by decide +kernel

theorem checked34 : test 34 0 41 = true := by
  have r0 : test 34 0 27 = true := by
    have u0 : test 34 0 13 = true := by decide +kernel
    have u13 : test 34 13 8 = true := by decide +kernel
    have u21 : test 34 21 6 = true := by decide +kernel
    have v21 : test 34 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 34 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 34 27 11 = true := by
    have u27 : test 34 27 3 = true := by decide +kernel
    have u30 : test 34 30 4 = true := by decide +kernel
    have u34 : test 34 34 4 = true := by decide +kernel
    have v7 : test 34 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 34 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 34 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 34 38 3 = true := by decide +kernel
  have h41 : test 34 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
