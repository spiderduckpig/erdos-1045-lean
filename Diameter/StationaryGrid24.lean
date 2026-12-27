module

public import Diameter.StationaryGrid24Part01
import Diameter.BuildAfterMatrixFrame46

@[expose] public section

namespace Erdos1045.Stationary.Order24

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem defect_checked : Grid.checkDefect precond jgrid 75 = true :=
  SecantMatrix.Packed.close_implies_direct
    (r := ⟨2^192, 2^191, 2^85, 2^90⟩) (m := 75) (n := 75) (k := 75)
    (A := precond) (B := jgrid) (target := fun i j => if i = j then 10^33 else 0)
    (tol := 10^28) (by decide +kernel)

end Erdos1045.Stationary.Order24
