module

public import Diameter.MatrixLoser22Input
import Diameter.BuildGroup0257

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser22

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good80 : good 80 = true := by decide +kernel

theorem checked80 : test 80 0 45 = true := by
  have r0 : test 80 0 27 = true := by
    have u0 : test 80 0 10 = true := by decide +kernel
    have u10 : test 80 10 6 = true := by decide +kernel
    have u16 : test 80 16 6 = true := by decide +kernel
    have u22 : test 80 22 5 = true := by decide +kernel
    have v16 : test 80 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 80 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 80 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 80 27 11 = true := by
    have u27 : test 80 27 3 = true := by decide +kernel
    have u30 : test 80 30 4 = true := by decide +kernel
    have u34 : test 80 34 4 = true := by decide +kernel
    have v7 : test 80 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 80 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 80 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 80 38 7 = true := by
    have u38 : test 80 38 4 = true := by decide +kernel
    have u42 : test 80 42 3 = true := by decide +kernel
    have v7 : test 80 38 7 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 3) u38 u42
    exact v7
  have h45 : test 80 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good40 : good 40 = true := by decide +kernel

theorem checked40 : test 40 0 45 = true := by
  have r0 : test 40 0 27 = true := by
    have u0 : test 40 0 10 = true := by decide +kernel
    have u10 : test 40 10 6 = true := by decide +kernel
    have u16 : test 40 16 6 = true := by decide +kernel
    have u22 : test 40 22 5 = true := by decide +kernel
    have v16 : test 40 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 40 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 40 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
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
  have r38 : test 40 38 7 = true := by
    have u38 : test 40 38 4 = true := by decide +kernel
    have u42 : test 40 42 3 = true := by decide +kernel
    have v7 : test 40 38 7 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 3) u38 u42
    exact v7
  have h45 : test 40 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good32 : good 32 = true := by decide +kernel

theorem checked32 : test 32 0 45 = true := by
  have r0 : test 32 0 27 = true := by
    have u0 : test 32 0 10 = true := by decide +kernel
    have u10 : test 32 10 6 = true := by decide +kernel
    have u16 : test 32 16 6 = true := by decide +kernel
    have u22 : test 32 22 5 = true := by decide +kernel
    have v16 : test 32 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 32 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 32 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 32 27 11 = true := by
    have u27 : test 32 27 3 = true := by decide +kernel
    have u30 : test 32 30 4 = true := by decide +kernel
    have u34 : test 32 34 4 = true := by decide +kernel
    have v7 : test 32 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 32 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 32 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 32 38 7 = true := by
    have u38 : test 32 38 4 = true := by decide +kernel
    have u42 : test 32 42 3 = true := by decide +kernel
    have v7 : test 32 38 7 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 3) u38 u42
    exact v7
  have h45 : test 32 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

end Erdos1045.SecantMatrix.Loser22
