module

public import Diameter.MatrixLoser14Input
import Diameter.BuildGroup0310

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser14

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good8 : good 8 = true := by decide +kernel

theorem checked8 : test 8 0 29 = true := by
  have r0 : test 8 0 27 = true := by
    have u0 : test 8 0 14 = true := by decide +kernel
    have u14 : test 8 14 8 = true := by decide +kernel
    have u22 : test 8 22 5 = true := by decide +kernel
    have v22 : test 8 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 8) u0 u14
    have v27 : test 8 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 8 27 2 = true := by decide +kernel
  have h29 : test 8 0 29 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 2) r0 r27
  exact h29

theorem good10 : good 10 = true := by decide +kernel

theorem checked10 : test 10 0 29 = true := by
  have r0 : test 10 0 27 = true := by
    have u0 : test 10 0 14 = true := by decide +kernel
    have u14 : test 10 14 8 = true := by decide +kernel
    have u22 : test 10 22 5 = true := by decide +kernel
    have v22 : test 10 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 8) u0 u14
    have v27 : test 10 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 10 27 2 = true := by decide +kernel
  have h29 : test 10 0 29 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 2) r0 r27
  exact h29

theorem good18 : good 18 = true := by decide +kernel

theorem checked18 : test 18 0 29 = true := by
  have r0 : test 18 0 27 = true := by
    have u0 : test 18 0 14 = true := by decide +kernel
    have u14 : test 18 14 8 = true := by decide +kernel
    have u22 : test 18 22 5 = true := by decide +kernel
    have v22 : test 18 0 22 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 8) u0 u14
    have v27 : test 18 0 27 = true :=
      Fixed.scan_join (a := 0) (b := 22) (c := 5) v22 u22
    exact v27
  have r27 : test 18 27 2 = true := by decide +kernel
  have h29 : test 18 0 29 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 2) r0 r27
  exact h29

end Erdos1045.SecantMatrix.Loser14
