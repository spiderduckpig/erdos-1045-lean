module

public import Diameter.Defs
public import Diameter.SecantRootPrices40
public import Diameter.MatrixRoot40
public import Diameter.WordGridRegion
import Diameter.BuildGroup0405

/-!
# The stationary comparison in the grid region at order 40
-/

@[expose] public section

namespace Erdos1045.Secant.Order40

open Stationary.Order40 (root)

theorem winner :
    Word.GridWinner 20 root (priceL 8064) (priceK 8064) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 20)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 20)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative SecantMatrix.Root40.negative

end Erdos1045.Secant.Order40
