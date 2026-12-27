module

public import Diameter.Defs
public import Diameter.SecantRootPrices46
public import Diameter.MatrixRoot46
public import Diameter.WordGridRegion
import Diameter.BuildGroup0423

/-!
# The stationary comparison in the grid region at order 46
-/

@[expose] public section

namespace Erdos1045.Secant.Order46

open Stationary.Order46 (root)

theorem winner :
    Word.GridWinner 23 root (priceL 32512) (priceK 32512) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 23)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 23)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative SecantMatrix.Root46.negative

end Erdos1045.Secant.Order46
