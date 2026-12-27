module

public import Diameter.MatrixLoser26Input
import Diameter.MatrixLoser26Group0
import Diameter.BuildAfterStationarySamples120Mid

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser26

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good232 : good 232 = true := by decide +kernel

theorem checked232 : test 232 0 53 = true := by
  have r0 : test 232 0 27 = true := by decide +kernel
  have r27 : test 232 27 11 = true := by decide +kernel
  have h38 : test 232 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 232 38 9 = true := by decide +kernel
  have h47 : test 232 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 232 47 6 = true := by decide +kernel
  have h53 : test 232 0 53 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 6) h47 r47
  exact h53

end Erdos1045.SecantMatrix.Loser26
