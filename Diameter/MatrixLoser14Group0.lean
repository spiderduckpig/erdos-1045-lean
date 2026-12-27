module

public import Diameter.MatrixLoser14Input
import Diameter.BuildAfterSecantFamily122Part01

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser14

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good0 : good 0 = true := by decide +kernel

theorem checked0 : test 0 0 29 = true := by
  have r0 : test 0 0 27 = true := by decide +kernel
  have r27 : test 0 27 2 = true := by decide +kernel
  have h29 : test 0 0 29 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 2) r0 r27
  exact h29

theorem good2 : good 2 = true := by decide +kernel

theorem checked2 : test 2 0 29 = true := by
  have r0 : test 2 0 27 = true := by decide +kernel
  have r27 : test 2 27 2 = true := by decide +kernel
  have h29 : test 2 0 29 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 2) r0 r27
  exact h29

theorem good4 : good 4 = true := by decide +kernel

theorem checked4 : test 4 0 29 = true := by
  have r0 : test 4 0 27 = true := by decide +kernel
  have r27 : test 4 27 2 = true := by decide +kernel
  have h29 : test 4 0 29 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 2) r0 r27
  exact h29

end Erdos1045.SecantMatrix.Loser14
