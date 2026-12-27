module

public import Diameter.MatrixLoser20Input
import Diameter.BuildGroup0215

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good4 : good 4 = true := by decide +kernel

theorem checked4 : test 4 0 41 = true := by
  have r0 : test 4 0 27 = true := by
    have u0 : test 4 0 13 = true := by decide +kernel
    have u13 : test 4 13 8 = true := by decide +kernel
    have u21 : test 4 21 6 = true := by decide +kernel
    have v21 : test 4 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 4 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 4 27 11 = true := by
    have u27 : test 4 27 3 = true := by decide +kernel
    have u30 : test 4 30 4 = true := by decide +kernel
    have u34 : test 4 34 4 = true := by decide +kernel
    have v7 : test 4 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 4 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 4 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 4 38 3 = true := by decide +kernel
  have h41 : test 4 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good2 : good 2 = true := by decide +kernel

theorem checked2 : test 2 0 41 = true := by
  have r0 : test 2 0 27 = true := by
    have u0 : test 2 0 13 = true := by decide +kernel
    have u13 : test 2 13 8 = true := by decide +kernel
    have u21 : test 2 21 6 = true := by decide +kernel
    have v21 : test 2 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 2 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 2 27 11 = true := by
    have u27 : test 2 27 3 = true := by decide +kernel
    have u30 : test 2 30 4 = true := by decide +kernel
    have u34 : test 2 34 4 = true := by decide +kernel
    have v7 : test 2 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 2 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 2 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 2 38 3 = true := by decide +kernel
  have h41 : test 2 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good0 : good 0 = true := by decide +kernel

theorem checked0 : test 0 0 41 = true := by
  have r0 : test 0 0 27 = true := by
    have u0 : test 0 0 13 = true := by decide +kernel
    have u13 : test 0 13 8 = true := by decide +kernel
    have u21 : test 0 21 6 = true := by decide +kernel
    have v21 : test 0 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 0 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 0 27 11 = true := by
    have u27 : test 0 27 3 = true := by decide +kernel
    have u30 : test 0 30 4 = true := by decide +kernel
    have u34 : test 0 34 4 = true := by decide +kernel
    have v7 : test 0 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 0 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 0 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 0 38 3 = true := by decide +kernel
  have h41 : test 0 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
