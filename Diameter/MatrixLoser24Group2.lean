module

public import Diameter.MatrixLoser24Input
import Diameter.MatrixLoser24Group1

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser24

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem good104 : good 104 = true := by decide +kernel

theorem checked104 : test 104 0 49 = true := by
  have r0 : test 104 0 27 = true := by decide +kernel
  have r27 : test 104 27 11 = true := by decide +kernel
  have h38 : test 104 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 104 38 9 = true := by decide +kernel
  have h47 : test 104 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 104 47 2 = true := by decide +kernel
  have h49 : test 104 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 2) h47 r47
  exact h49

theorem good48 : good 48 = true := by decide +kernel

theorem checked48 : test 48 0 49 = true := by
  have r0 : test 48 0 27 = true := by decide +kernel
  have r27 : test 48 27 11 = true := by decide +kernel
  have h38 : test 48 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 27) (c := 11) r0 r27
  have r38 : test 48 38 9 = true := by decide +kernel
  have h47 : test 48 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 9) h38 r38
  have r47 : test 48 47 2 = true := by decide +kernel
  have h49 : test 48 0 49 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 2) h47 r47
  exact h49

end Erdos1045.SecantMatrix.Loser24
