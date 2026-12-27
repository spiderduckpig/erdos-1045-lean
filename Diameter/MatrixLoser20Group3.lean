module

public import Diameter.MatrixLoser20Input
import Diameter.BuildGroup0292

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good76 : good 76 = true := by decide +kernel

theorem checked76 : test 76 0 41 = true := by
  have r0 : test 76 0 27 = true := by
    have u0 : test 76 0 13 = true := by decide +kernel
    have u13 : test 76 13 8 = true := by decide +kernel
    have u21 : test 76 21 6 = true := by decide +kernel
    have v21 : test 76 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 76 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 76 27 11 = true := by
    have u27 : test 76 27 3 = true := by decide +kernel
    have u30 : test 76 30 4 = true := by decide +kernel
    have u34 : test 76 34 4 = true := by decide +kernel
    have v7 : test 76 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 76 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 76 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 76 38 3 = true := by decide +kernel
  have h41 : test 76 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good178 : good 178 = true := by decide +kernel

theorem checked178 : test 178 0 41 = true := by
  have r0 : test 178 0 27 = true := by
    have u0 : test 178 0 13 = true := by decide +kernel
    have u13 : test 178 13 8 = true := by decide +kernel
    have u21 : test 178 21 6 = true := by decide +kernel
    have v21 : test 178 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 178 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 178 27 11 = true := by
    have u27 : test 178 27 3 = true := by decide +kernel
    have u30 : test 178 30 4 = true := by decide +kernel
    have u34 : test 178 34 4 = true := by decide +kernel
    have v7 : test 178 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 178 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 178 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 178 38 3 = true := by decide +kernel
  have h41 : test 178 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

theorem good172 : good 172 = true := by decide +kernel

theorem checked172 : test 172 0 41 = true := by
  have r0 : test 172 0 27 = true := by
    have u0 : test 172 0 13 = true := by decide +kernel
    have u13 : test 172 13 8 = true := by decide +kernel
    have u21 : test 172 21 6 = true := by decide +kernel
    have v21 : test 172 0 21 = true :=
      Fixed.scan_join (a := 0) (b := 13) (c := 8) u0 u13
    have v27 : test 172 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 21) (c := 6) v21 u21
    exact v27
  have r27 : test 172 27 11 = true := by
    have u27 : test 172 27 3 = true := by decide +kernel
    have u30 : test 172 30 4 = true := by decide +kernel
    have u34 : test 172 34 4 = true := by decide +kernel
    have v7 : test 172 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 172 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 172 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 172 38 3 = true := by decide +kernel
  have h41 : test 172 0 41 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 3) h38 r38
  exact h41

end Erdos1045.SecantMatrix.Loser20
