module

public import Diameter.MatrixLoser20Input
import Diameter.BuildGroup0198

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good48 : good 48 = true := by decide +kernel

theorem checked48 : test 48 0 41 = true := by
  have r0 : test 48 0 27 = true := by
    have u0 : test 48 0 13 = true := by decide +kernel
    have u13 : test 48 13 8 = true := by decide +kernel
    have u21 : test 48 21 6 = true := by decide +kernel
    have v21 : test 48 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 48 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 48 27 11 = true := by
    have u27 : test 48 27 3 = true := by decide +kernel
    have u30 : test 48 30 4 = true := by decide +kernel
    have u34 : test 48 34 4 = true := by decide +kernel
    have v7 : test 48 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 48 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 48 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 48 38 3 = true := by decide +kernel
  have h41 : test 48 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good88 : good 88 = true := by decide +kernel

theorem checked88 : test 88 0 41 = true := by
  have r0 : test 88 0 27 = true := by
    have u0 : test 88 0 13 = true := by decide +kernel
    have u13 : test 88 13 8 = true := by decide +kernel
    have u21 : test 88 21 6 = true := by decide +kernel
    have v21 : test 88 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 88 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 88 27 11 = true := by
    have u27 : test 88 27 3 = true := by decide +kernel
    have u30 : test 88 30 4 = true := by decide +kernel
    have u34 : test 88 34 4 = true := by decide +kernel
    have v7 : test 88 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 88 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 88 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 88 38 3 = true := by decide +kernel
  have h41 : test 88 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good24 : good 24 = true := by decide +kernel

theorem checked24 : test 24 0 41 = true := by
  have r0 : test 24 0 27 = true := by
    have u0 : test 24 0 13 = true := by decide +kernel
    have u13 : test 24 13 8 = true := by decide +kernel
    have u21 : test 24 21 6 = true := by decide +kernel
    have v21 : test 24 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 24 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 24 27 11 = true := by
    have u27 : test 24 27 3 = true := by decide +kernel
    have u30 : test 24 30 4 = true := by decide +kernel
    have u34 : test 24 34 4 = true := by decide +kernel
    have v7 : test 24 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 24 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 24 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 24 38 3 = true := by decide +kernel
  have h41 : test 24 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
