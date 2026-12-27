module

public import Diameter.MatrixLoser20Input
import Diameter.BuildGroup0293

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good84 : good 84 = true := by decide +kernel

theorem checked84 : test 84 0 41 = true := by
  have r0 : test 84 0 27 = true := by
    have u0 : test 84 0 13 = true := by decide +kernel
    have u13 : test 84 13 8 = true := by decide +kernel
    have u21 : test 84 21 6 = true := by decide +kernel
    have v21 : test 84 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 84 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 84 27 11 = true := by
    have u27 : test 84 27 3 = true := by decide +kernel
    have u30 : test 84 30 4 = true := by decide +kernel
    have u34 : test 84 34 4 = true := by decide +kernel
    have v7 : test 84 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 84 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 84 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 84 38 3 = true := by decide +kernel
  have h41 : test 84 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good72 : good 72 = true := by decide +kernel

theorem checked72 : test 72 0 41 = true := by
  have r0 : test 72 0 27 = true := by
    have u0 : test 72 0 13 = true := by decide +kernel
    have u13 : test 72 13 8 = true := by decide +kernel
    have u21 : test 72 21 6 = true := by decide +kernel
    have v21 : test 72 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 72 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 72 27 11 = true := by
    have u27 : test 72 27 3 = true := by decide +kernel
    have u30 : test 72 30 4 = true := by decide +kernel
    have u34 : test 72 34 4 = true := by decide +kernel
    have v7 : test 72 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 72 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 72 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 72 38 3 = true := by decide +kernel
  have h41 : test 72 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good148 : good 148 = true := by decide +kernel

theorem checked148 : test 148 0 41 = true := by
  have r0 : test 148 0 27 = true := by
    have u0 : test 148 0 13 = true := by decide +kernel
    have u13 : test 148 13 8 = true := by decide +kernel
    have u21 : test 148 21 6 = true := by decide +kernel
    have v21 : test 148 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 148 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 148 27 11 = true := by
    have u27 : test 148 27 3 = true := by decide +kernel
    have u30 : test 148 30 4 = true := by decide +kernel
    have u34 : test 148 34 4 = true := by decide +kernel
    have v7 : test 148 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 148 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 148 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 148 38 3 = true := by decide +kernel
  have h41 : test 148 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
