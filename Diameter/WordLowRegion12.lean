module

public import Diameter.WordLowRegion
public import Diameter.SecantFamily12
import Diameter.BuildAfterWordLowRegion14

/-!
# Comparison bounds at order 12
-/

@[expose] public section

namespace Erdos1045.Word

open Secant

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem region12 :
    Region 6 Order12.capAngle Order12.capLength Order12.tau Order12.delta := by
  have ht : (Low.row 12).tau = Order12.tau := by decide +kernel
  have hd : (Low.row 12).delta = Order12.delta := by decide +kernel
  have hb : ∀ i j : Fin 12, j < i → Order12.B i j = Low.angle 12 (layer i j) := by
    decide +kernel
  have hu : ∀ i j : Fin 12, j < i → Order12.U i j = Low.length 12 (layer i j) := by
    decide +kernel
  rw [← ht, ← hd]
  exact Low.region (m := 6) (by decide)
    (fun i j h => congrArg (fun q : ℚ => (q : ℝ)) (hb i j h))
    (fun i j h => congrArg (fun q : ℚ => (q : ℝ)) (hu i j h))

end Erdos1045.Word
