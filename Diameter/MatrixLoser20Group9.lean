module

public import Diameter.MatrixLoser20Input
import Diameter.BuildGroup0289

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good8 : good 8 = true := by decide +kernel

theorem checked8 : test 8 0 41 = true := by
  have r0 : test 8 0 27 = true := by
    have u0 : test 8 0 13 = true := by decide +kernel
    have u13 : test 8 13 8 = true := by decide +kernel
    have u21 : test 8 21 6 = true := by decide +kernel
    have v21 : test 8 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 8 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 8 27 11 = true := by
    have u27 : test 8 27 3 = true := by decide +kernel
    have u30 : test 8 30 4 = true := by decide +kernel
    have u34 : test 8 34 4 = true := by decide +kernel
    have v7 : test 8 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 8 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 8 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 8 38 3 = true := by decide +kernel
  have h41 : test 8 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good18 : good 18 = true := by decide +kernel

theorem checked18 : test 18 0 41 = true := by
  have r0 : test 18 0 27 = true := by
    have u0 : test 18 0 13 = true := by decide +kernel
    have u13 : test 18 13 8 = true := by decide +kernel
    have u21 : test 18 21 6 = true := by decide +kernel
    have v21 : test 18 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 18 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 18 27 11 = true := by
    have u27 : test 18 27 3 = true := by decide +kernel
    have u30 : test 18 30 4 = true := by decide +kernel
    have u34 : test 18 34 4 = true := by decide +kernel
    have v7 : test 18 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 18 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 18 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 18 38 3 = true := by decide +kernel
  have h41 : test 18 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good10 : good 10 = true := by decide +kernel

theorem checked10 : test 10 0 41 = true := by
  have r0 : test 10 0 27 = true := by
    have u0 : test 10 0 13 = true := by decide +kernel
    have u13 : test 10 13 8 = true := by decide +kernel
    have u21 : test 10 21 6 = true := by decide +kernel
    have v21 : test 10 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 10 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 10 27 11 = true := by
    have u27 : test 10 27 3 = true := by decide +kernel
    have u30 : test 10 30 4 = true := by decide +kernel
    have u34 : test 10 34 4 = true := by decide +kernel
    have v7 : test 10 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 10 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 10 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 10 38 3 = true := by decide +kernel
  have h41 : test 10 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
