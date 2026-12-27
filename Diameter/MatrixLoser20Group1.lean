module

public import Diameter.MatrixLoser20Input
import Diameter.BuildGroup0291

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good52 : good 52 = true := by decide +kernel

theorem checked52 : test 52 0 41 = true := by
  have r0 : test 52 0 27 = true := by
    have u0 : test 52 0 13 = true := by decide +kernel
    have u13 : test 52 13 8 = true := by decide +kernel
    have u21 : test 52 21 6 = true := by decide +kernel
    have v21 : test 52 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 52 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 52 27 11 = true := by
    have u27 : test 52 27 3 = true := by decide +kernel
    have u30 : test 52 30 4 = true := by decide +kernel
    have u34 : test 52 34 4 = true := by decide +kernel
    have v7 : test 52 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 52 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 52 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 52 38 3 = true := by decide +kernel
  have h41 : test 52 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good100 : good 100 = true := by decide +kernel

theorem checked100 : test 100 0 41 = true := by
  have r0 : test 100 0 27 = true := by
    have u0 : test 100 0 13 = true := by decide +kernel
    have u13 : test 100 13 8 = true := by decide +kernel
    have u21 : test 100 21 6 = true := by decide +kernel
    have v21 : test 100 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 100 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 100 27 11 = true := by
    have u27 : test 100 27 3 = true := by decide +kernel
    have u30 : test 100 30 4 = true := by decide +kernel
    have u34 : test 100 34 4 = true := by decide +kernel
    have v7 : test 100 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 100 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 100 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 100 38 3 = true := by decide +kernel
  have h41 : test 100 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good92 : good 92 = true := by decide +kernel

theorem checked92 : test 92 0 41 = true := by
  have r0 : test 92 0 27 = true := by
    have u0 : test 92 0 13 = true := by decide +kernel
    have u13 : test 92 13 8 = true := by decide +kernel
    have u21 : test 92 21 6 = true := by decide +kernel
    have v21 : test 92 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 92 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 92 27 11 = true := by
    have u27 : test 92 27 3 = true := by decide +kernel
    have u30 : test 92 30 4 = true := by decide +kernel
    have u34 : test 92 34 4 = true := by decide +kernel
    have v7 : test 92 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 92 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 92 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 92 38 3 = true := by decide +kernel
  have h41 : test 92 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
