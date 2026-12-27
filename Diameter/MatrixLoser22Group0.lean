module

public import Diameter.MatrixLoser22Input
import Diameter.BuildGroup0239

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser22

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good56 : good 56 = true := by decide +kernel

theorem checked56 : test 56 0 45 = true := by
  have r0 : test 56 0 27 = true := by
    have u0 : test 56 0 10 = true := by decide +kernel
    have u10 : test 56 10 6 = true := by decide +kernel
    have u16 : test 56 16 6 = true := by decide +kernel
    have u22 : test 56 22 5 = true := by decide +kernel
    have v16 : test 56 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 56 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 56 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 56 27 11 = true := by
    have u27 : test 56 27 3 = true := by decide +kernel
    have u30 : test 56 30 4 = true := by decide +kernel
    have u34 : test 56 34 4 = true := by decide +kernel
    have v7 : test 56 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 56 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 56 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 56 38 7 = true := by
    have u38 : test 56 38 4 = true := by decide +kernel
    have u42 : test 56 42 3 = true := by decide +kernel
    have v7 : test 56 38 7 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 3) u38 u42
    exact v7
  have h45 : test 56 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good184 : good 184 = true := by decide +kernel

theorem checked184 : test 184 0 45 = true := by
  have r0 : test 184 0 27 = true := by
    have u0 : test 184 0 10 = true := by decide +kernel
    have u10 : test 184 10 6 = true := by decide +kernel
    have u16 : test 184 16 6 = true := by decide +kernel
    have u22 : test 184 22 5 = true := by decide +kernel
    have v16 : test 184 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 184 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 184 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 184 27 11 = true := by
    have u27 : test 184 27 3 = true := by decide +kernel
    have u30 : test 184 30 4 = true := by decide +kernel
    have u34 : test 184 34 4 = true := by decide +kernel
    have v7 : test 184 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 184 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 184 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 184 38 7 = true := by
    have u38 : test 184 38 4 = true := by decide +kernel
    have u42 : test 184 42 3 = true := by decide +kernel
    have v7 : test 184 38 7 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 3) u38 u42
    exact v7
  have h45 : test 184 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

theorem good104 : good 104 = true := by decide +kernel

theorem checked104 : test 104 0 45 = true := by
  have r0 : test 104 0 27 = true := by
    have u0 : test 104 0 10 = true := by decide +kernel
    have u10 : test 104 10 6 = true := by decide +kernel
    have u16 : test 104 16 6 = true := by decide +kernel
    have u22 : test 104 22 5 = true := by decide +kernel
    have v16 : test 104 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v22 : test 104 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 6) v16 u16
    have v27 : test 104 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 104 27 11 = true := by
    have u27 : test 104 27 3 = true := by decide +kernel
    have u30 : test 104 30 4 = true := by decide +kernel
    have u34 : test 104 34 4 = true := by decide +kernel
    have v7 : test 104 27 7 = true :=
      Fixed.scan_join (a := 27) (b := 3) (c := 4) u27 u30
    have v11 : test 104 27 11 = true :=
      Fixed.scan_join (a := 27) (b := 7) (c := 4) v7 u34
    exact v11
  have h38 : test 104 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 104 38 7 = true := by
    have u38 : test 104 38 4 = true := by decide +kernel
    have u42 : test 104 42 3 = true := by decide +kernel
    have v7 : test 104 38 7 = true :=
      Fixed.scan_join (a := 38) (b := 4) (c := 3) u38 u42
    exact v7
  have h45 : test 104 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  exact h45

end Erdos1045.SecantMatrix.Loser22
