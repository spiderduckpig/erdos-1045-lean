module

public import Diameter.Defs
public import Diameter.SecantRootPrices42
public import Diameter.MatrixRoot42
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 42
-/

@[expose] public section

namespace Erdos1045.Secant.Order42

open Stationary.Order42 (root)

theorem winner :
    Word.GridWinner 21 root (priceL 16256) (priceK 16256) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 21)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 21)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative SecantMatrix.Root42.negative

end Erdos1045.Secant.Order42
