module

public import Diameter.MatrixLoser14Input
import Diameter.MatrixLoser14Group1

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser14

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good20 : good 20 = true := by decide +kernel

theorem checked20 : test 20 0 29 = true := by
  have r0 : test 20 0 27 = true := by decide +kernel
  have r27 : test 20 27 2 = true := by decide +kernel
  have h29 : test 20 0 29 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 2) r0 r27
  exact h29

theorem good42 : good 42 = true := by decide +kernel

theorem checked42 : test 42 0 29 = true := by
  have r0 : test 42 0 27 = true := by decide +kernel
  have r27 : test 42 27 2 = true := by decide +kernel
  have h29 : test 42 0 29 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 2) r0 r27
  exact h29

end Erdos1045.SecantMatrix.Loser14
