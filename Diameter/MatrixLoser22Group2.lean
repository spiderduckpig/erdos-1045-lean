module

public import Diameter.MatrixLoser22Input
import Diameter.BuildGroup0251

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser22

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good92 : good 92 = true := by decide +kernel

theorem checked92 : test 92 0 45 = true := by
  have r0 : test 92 0 27 = true := by
    have u0 : test 92 0 10 = true := by decide +kernel
    have u10 : test 92 10 6 = true := by decide +kernel
    have u16 : test 92 16 6 = true := by decide +kernel
    have u22 : test 92 22 5 = true := by decide +kernel
    have v16 : test 92 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 92 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 92 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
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
  have r38 : test 92 38 7 = true := by
    have u38 : test 92 38 4 = true := by decide +kernel
    have u42 : test 92 42 3 = true := by decide +kernel
    have v7 : test 92 38 7 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 3) u38 u42
    exact v7
  have h45 : test 92 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good52 : good 52 = true := by decide +kernel

theorem checked52 : test 52 0 45 = true := by
  have r0 : test 52 0 27 = true := by
    have u0 : test 52 0 10 = true := by decide +kernel
    have u10 : test 52 10 6 = true := by decide +kernel
    have u16 : test 52 16 6 = true := by decide +kernel
    have u22 : test 52 22 5 = true := by decide +kernel
    have v16 : test 52 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 52 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 52 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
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
  have r38 : test 52 38 7 = true := by
    have u38 : test 52 38 4 = true := by decide +kernel
    have u42 : test 52 42 3 = true := by decide +kernel
    have v7 : test 52 38 7 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 3) u38 u42
    exact v7
  have h45 : test 52 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good24 : good 24 = true := by decide +kernel

theorem checked24 : test 24 0 45 = true := by
  have r0 : test 24 0 27 = true := by
    have u0 : test 24 0 10 = true := by decide +kernel
    have u10 : test 24 10 6 = true := by decide +kernel
    have u16 : test 24 16 6 = true := by decide +kernel
    have u22 : test 24 22 5 = true := by decide +kernel
    have v16 : test 24 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 24 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 24 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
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
  have r38 : test 24 38 7 = true := by
    have u38 : test 24 38 4 = true := by decide +kernel
    have u42 : test 24 42 3 = true := by decide +kernel
    have v7 : test 24 38 7 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 3) u38 u42
    exact v7
  have h45 : test 24 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

end Erdos1045.SecantMatrix.Loser22
