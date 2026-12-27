module

public import Diameter.Defs
public import Diameter.SecantRootPrices38
public import Diameter.MatrixRoot38
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 38
-/

@[expose] public section

namespace Erdos1045.Secant.Order38

open Stationary.Order38 (root)

theorem winner :
    Word.GridWinner 19 root (priceL 4032) (priceK 4032) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 19)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 19)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative SecantMatrix.Root38.negative

end Erdos1045.Secant.Order38
