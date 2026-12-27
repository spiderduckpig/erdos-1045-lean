module

public import Diameter.MatrixLoser22Input
import Diameter.BuildGroup0245

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser22

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good216 : good 216 = true := by decide +kernel

theorem checked216 : test 216 0 45 = true := by
  have r0 : test 216 0 27 = true := by
    have u0 : test 216 0 10 = true := by decide +kernel
    have u10 : test 216 10 6 = true := by decide +kernel
    have u16 : test 216 16 6 = true := by decide +kernel
    have u22 : test 216 22 5 = true := by decide +kernel
    have v16 : test 216 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 216 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 216 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 216 27 11 = true := by
    have u27 : test 216 27 3 = true := by decide +kernel
    have u30 : test 216 30 4 = true := by decide +kernel
    have u34 : test 216 34 4 = true := by decide +kernel
    have v7 : test 216 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 216 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 216 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 216 38 7 = true := by
    have u38 : test 216 38 4 = true := by decide +kernel
    have u42 : test 216 42 3 = true := by decide +kernel
    have v7 : test 216 38 7 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 3) u38 u42
    exact v7
  have h45 : test 216 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good48 : good 48 = true := by decide +kernel

theorem checked48 : test 48 0 45 = true := by
  have r0 : test 48 0 27 = true := by
    have u0 : test 48 0 10 = true := by decide +kernel
    have u10 : test 48 10 6 = true := by decide +kernel
    have u16 : test 48 16 6 = true := by decide +kernel
    have u22 : test 48 22 5 = true := by decide +kernel
    have v16 : test 48 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 48 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 48 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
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
  have r38 : test 48 38 7 = true := by
    have u38 : test 48 38 4 = true := by decide +kernel
    have u42 : test 48 42 3 = true := by decide +kernel
    have v7 : test 48 38 7 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 3) u38 u42
    exact v7
  have h45 : test 48 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good88 : good 88 = true := by decide +kernel

theorem checked88 : test 88 0 45 = true := by
  have r0 : test 88 0 27 = true := by
    have u0 : test 88 0 10 = true := by decide +kernel
    have u10 : test 88 10 6 = true := by decide +kernel
    have u16 : test 88 16 6 = true := by decide +kernel
    have u22 : test 88 22 5 = true := by decide +kernel
    have v16 : test 88 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 88 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 88 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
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
  have r38 : test 88 38 7 = true := by
    have u38 : test 88 38 4 = true := by decide +kernel
    have u42 : test 88 42 3 = true := by decide +kernel
    have v7 : test 88 38 7 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 3) u38 u42
    exact v7
  have h45 : test 88 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

end Erdos1045.SecantMatrix.Loser22
