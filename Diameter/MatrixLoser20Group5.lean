module

public import Diameter.MatrixLoser20Input
import Diameter.BuildGroup0208

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good82 : good 82 = true := by decide +kernel

theorem checked82 : test 82 0 41 = true := by
  have r0 : test 82 0 27 = true := by
    have u0 : test 82 0 13 = true := by decide +kernel
    have u13 : test 82 13 8 = true := by decide +kernel
    have u21 : test 82 21 6 = true := by decide +kernel
    have v21 : test 82 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 82 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 82 27 11 = true := by
    have u27 : test 82 27 3 = true := by decide +kernel
    have u30 : test 82 30 4 = true := by decide +kernel
    have u34 : test 82 34 4 = true := by decide +kernel
    have v7 : test 82 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 82 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 82 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 82 38 3 = true := by decide +kernel
  have h41 : test 82 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good12 : good 12 = true := by decide +kernel

theorem checked12 : test 12 0 41 = true := by
  have r0 : test 12 0 27 = true := by
    have u0 : test 12 0 13 = true := by decide +kernel
    have u13 : test 12 13 8 = true := by decide +kernel
    have u21 : test 12 21 6 = true := by decide +kernel
    have v21 : test 12 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 12 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 12 27 11 = true := by
    have u27 : test 12 27 3 = true := by decide +kernel
    have u30 : test 12 30 4 = true := by decide +kernel
    have u34 : test 12 34 4 = true := by decide +kernel
    have v7 : test 12 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 12 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 12 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 12 38 3 = true := by decide +kernel
  have h41 : test 12 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good36 : good 36 = true := by decide +kernel

theorem checked36 : test 36 0 41 = true := by
  have r0 : test 36 0 27 = true := by
    have u0 : test 36 0 13 = true := by decide +kernel
    have u13 : test 36 13 8 = true := by decide +kernel
    have u21 : test 36 21 6 = true := by decide +kernel
    have v21 : test 36 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 36 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 36 27 11 = true := by
    have u27 : test 36 27 3 = true := by decide +kernel
    have u30 : test 36 30 4 = true := by decide +kernel
    have u34 : test 36 34 4 = true := by decide +kernel
    have v7 : test 36 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 36 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 36 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 36 38 3 = true := by decide +kernel
  have h41 : test 36 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
