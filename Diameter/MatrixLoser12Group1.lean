module

public import Diameter.MatrixLoser12Input
import Diameter.BuildGroup0400

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser12

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good10 : good 10 = true := by decide +kernel

theorem checked10 : test 10 0 25 = true := by
  have r0 : test 10 0 25 = true := by
    have u0 : test 10 0 14 = true := by decide +kernel
    have u14 : test 10 14 6 = true := by decide +kernel
    have u20 : test 10 20 5 = true := by decide +kernel
    have v20 : test 10 0 20 = true :=
      Fixed.scan_join (a := 0) (b := 14) (c := 6) u0 u14
    have v25 : test 10 0 25 = true :=
      Fixed.scan_join (a := 0) (b := 20) (c := 5) v20 u20
    exact v25
  exact r0

end Erdos1045.SecantMatrix.Loser12
