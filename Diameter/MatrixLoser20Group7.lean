module

public import Diameter.MatrixLoser20Input
import Diameter.BuildGroup0286

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good146 : good 146 = true := by decide +kernel

theorem checked146 : test 146 0 41 = true := by
  have r0 : test 146 0 27 = true := by
    have u0 : test 146 0 13 = true := by decide +kernel
    have u13 : test 146 13 8 = true := by decide +kernel
    have u21 : test 146 21 6 = true := by decide +kernel
    have v21 : test 146 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 146 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 146 27 11 = true := by
    have u27 : test 146 27 3 = true := by decide +kernel
    have u30 : test 146 30 4 = true := by decide +kernel
    have u34 : test 146 34 4 = true := by decide +kernel
    have v7 : test 146 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 146 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 146 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 146 38 3 = true := by decide +kernel
  have h41 : test 146 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good16 : good 16 = true := by decide +kernel

theorem checked16 : test 16 0 41 = true := by
  have r0 : test 16 0 27 = true := by
    have u0 : test 16 0 13 = true := by decide +kernel
    have u13 : test 16 13 8 = true := by decide +kernel
    have u21 : test 16 21 6 = true := by decide +kernel
    have v21 : test 16 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 16 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 16 27 11 = true := by
    have u27 : test 16 27 3 = true := by decide +kernel
    have u30 : test 16 30 4 = true := by decide +kernel
    have u34 : test 16 34 4 = true := by decide +kernel
    have v7 : test 16 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 16 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 16 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 16 38 3 = true := by decide +kernel
  have h41 : test 16 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good74 : good 74 = true := by decide +kernel

theorem checked74 : test 74 0 41 = true := by
  have r0 : test 74 0 27 = true := by
    have u0 : test 74 0 13 = true := by decide +kernel
    have u13 : test 74 13 8 = true := by decide +kernel
    have u21 : test 74 21 6 = true := by decide +kernel
    have v21 : test 74 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 74 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 74 27 11 = true := by
    have u27 : test 74 27 3 = true := by decide +kernel
    have u30 : test 74 30 4 = true := by decide +kernel
    have u34 : test 74 34 4 = true := by decide +kernel
    have v7 : test 74 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 74 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 74 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 74 38 3 = true := by decide +kernel
  have h41 : test 74 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
