module

public import Diameter.Defs
public import Diameter.SecantRootPrices44
public import Diameter.MatrixRoot44
public import Diameter.WordGridRegion
import Diameter.BuildGroup0414

/-!
# The stationary comparison in the grid region at order 44
-/

@[expose] public section

namespace Erdos1045.Secant.Order44

open Stationary.Order44 (root)

theorem winner :
    Word.GridWinner 22 root (priceL 16256) (priceK 16256) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 22)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 22)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative SecantMatrix.Root44.negative

end Erdos1045.Secant.Order44
