module

public import Diameter.MatrixLoser14Input

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser14

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good0 : good 0 = true := by decide +kernel

theorem checked0 : test 0 0 29 = true := by
  have r0 : test 0 0 27 = true := by
    have u0 : test 0 0 14 = true := by decide +kernel
    have u14 : test 0 14 8 = true := by decide +kernel
    have u22 : test 0 22 5 = true := by decide +kernel
    have v22 : test 0 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 8) u0 u14
    have v27 : test 0 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 0 27 2 = true := by decide +kernel
  have h29 : test 0 0 29 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 2) r0 r27
  exact h29

theorem good2 : good 2 = true := by decide +kernel

theorem checked2 : test 2 0 29 = true := by
  have r0 : test 2 0 27 = true := by
    have u0 : test 2 0 14 = true := by decide +kernel
    have u14 : test 2 14 8 = true := by decide +kernel
    have u22 : test 2 22 5 = true := by decide +kernel
    have v22 : test 2 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 8) u0 u14
    have v27 : test 2 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 2 27 2 = true := by decide +kernel
  have h29 : test 2 0 29 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 2) r0 r27
  exact h29

theorem good4 : good 4 = true := by decide +kernel

theorem checked4 : test 4 0 29 = true := by
  have r0 : test 4 0 27 = true := by
    have u0 : test 4 0 14 = true := by decide +kernel
    have u14 : test 4 14 8 = true := by decide +kernel
    have u22 : test 4 22 5 = true := by decide +kernel
    have v22 : test 4 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 8) u0 u14
    have v27 : test 4 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 4 27 2 = true := by decide +kernel
  have h29 : test 4 0 29 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 2) r0 r27
  exact h29

end Erdos1045.SecantMatrix.Loser14
