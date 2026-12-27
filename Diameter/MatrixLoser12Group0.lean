module

public import Diameter.MatrixLoser12Input

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser12

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good0 : good 0 = true := by decide +kernel

theorem checked0 : test 0 0 25 = true := by
  have r0 : test 0 0 25 = true := by
    have u0 : test 0 0 14 = true := by decide +kernel
    have u14 : test 0 14 6 = true := by decide +kernel
    have u20 : test 0 20 5 = true := by decide +kernel
    have v20 : test 0 0 20 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 6) u0 u14
    have v25 : test 0 0 25 = true :=
      Fixed.scan_join (a := 0) (b := 20) (c := 5) v20 u20
    exact v25
  exact r0

theorem good2 : good 2 = true := by decide +kernel

theorem checked2 : test 2 0 25 = true := by
  have r0 : test 2 0 25 = true := by
    have u0 : test 2 0 14 = true := by decide +kernel
    have u14 : test 2 14 6 = true := by decide +kernel
    have u20 : test 2 20 5 = true := by decide +kernel
    have v20 : test 2 0 20 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 6) u0 u14
    have v25 : test 2 0 25 = true :=
      Fixed.scan_join (a := 0) (b := 20) (c := 5) v20 u20
    exact v25
  exact r0

theorem good4 : good 4 = true := by decide +kernel

theorem checked4 : test 4 0 25 = true := by
  have r0 : test 4 0 25 = true := by
    have u0 : test 4 0 14 = true := by decide +kernel
    have u14 : test 4 14 6 = true := by decide +kernel
    have u20 : test 4 20 5 = true := by decide +kernel
    have v20 : test 4 0 20 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 6) u0 u14
    have v25 : test 4 0 25 = true :=
      Fixed.scan_join (a := 0) (b := 20) (c := 5) v20 u20
    exact v25
  exact r0

end Erdos1045.SecantMatrix.Loser12
