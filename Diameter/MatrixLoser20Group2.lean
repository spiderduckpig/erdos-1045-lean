module

public import Diameter.MatrixLoser20Input
import Diameter.BuildGroup0277

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good204 : good 204 = true := by decide +kernel

theorem checked204 : test 204 0 41 = true := by
  have r0 : test 204 0 27 = true := by
    have u0 : test 204 0 13 = true := by decide +kernel
    have u13 : test 204 13 8 = true := by decide +kernel
    have u21 : test 204 21 6 = true := by decide +kernel
    have v21 : test 204 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 204 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 204 27 11 = true := by
    have u27 : test 204 27 3 = true := by decide +kernel
    have u30 : test 204 30 4 = true := by decide +kernel
    have u34 : test 204 34 4 = true := by decide +kernel
    have v7 : test 204 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 204 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 204 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 204 38 3 = true := by decide +kernel
  have h41 : test 204 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good44 : good 44 = true := by decide +kernel

theorem checked44 : test 44 0 41 = true := by
  have r0 : test 44 0 27 = true := by
    have u0 : test 44 0 13 = true := by decide +kernel
    have u13 : test 44 13 8 = true := by decide +kernel
    have u21 : test 44 21 6 = true := by decide +kernel
    have v21 : test 44 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 44 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 44 27 11 = true := by
    have u27 : test 44 27 3 = true := by decide +kernel
    have u30 : test 44 30 4 = true := by decide +kernel
    have u34 : test 44 34 4 = true := by decide +kernel
    have v7 : test 44 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 44 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 44 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 44 38 3 = true := by decide +kernel
  have h41 : test 44 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good40 : good 40 = true := by decide +kernel

theorem checked40 : test 40 0 41 = true := by
  have r0 : test 40 0 27 = true := by
    have u0 : test 40 0 13 = true := by decide +kernel
    have u13 : test 40 13 8 = true := by decide +kernel
    have u21 : test 40 21 6 = true := by decide +kernel
    have v21 : test 40 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 40 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 40 27 11 = true := by
    have u27 : test 40 27 3 = true := by decide +kernel
    have u30 : test 40 30 4 = true := by decide +kernel
    have u34 : test 40 34 4 = true := by decide +kernel
    have v7 : test 40 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 40 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 40 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 40 38 3 = true := by decide +kernel
  have h41 : test 40 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
