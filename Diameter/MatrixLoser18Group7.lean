module

public import Diameter.MatrixLoser18Input
import Diameter.MatrixLoser18Group6
import Diameter.BuildAfterFiltersReverseH

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good0 : good 0 = true := by decide +kernel

theorem checked0 : test 0 0 37 = true := by
  have r0 : test 0 0 27 = true := by decide +kernel
  have r27 : test 0 27 10 = true := by decide +kernel
  have h37 : test 0 0 37 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 10) r0 r27
  exact h37

end Erdos1045.SecantMatrix.Loser18
