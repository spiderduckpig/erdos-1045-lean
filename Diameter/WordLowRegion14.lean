module

public import Diameter.WordLowRegion
public import Diameter.SecantFamily14
import Diameter.BuildAfterSecantClose80

/-!
# Comparison bounds at order 14
-/

@[expose] public section

namespace Erdos1045.Word

open Secant

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem region14 :
    Region 7 Order14.capAngle Order14.capLength Order14.tau Order14.delta := by
  have ht : (Low.row 14).tau = Order14.tau := by decide +kernel
  have hd : (Low.row 14).delta = Order14.delta := by decide +kernel
  have hb : ∀ i j : Fin 14, j < i → Order14.B i j = Low.angle 14 (layer i j) := by
    decide +kernel
  have hu : ∀ i j : Fin 14, j < i → Order14.U i j = Low.length 14 (layer i j) := by
    decide +kernel
  rw [← ht, ← hd]
  exact Low.region (m := 7) (by decide)
    (fun i j h => congrArg (fun q : ℚ => (q : ℝ)) (hb i j h))
    (fun i j h => congrArg (fun q : ℚ => (q : ℝ)) (hu i j h))

end Erdos1045.Word
