module

public import Diameter.Defs
public import Diameter.SecantRootPrices34
public import Diameter.MatrixRoot34
public import Diameter.WordGridRegion
import Diameter.BuildGroup0375

/-!
# The stationary comparison in the grid region at order 34
-/

@[expose] public section

namespace Erdos1045.Secant.Order34

open Stationary.Order34 (root)

theorem winner :
    Word.GridWinner 17 root (priceL 1984) (priceK 1984) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 17)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 17)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative SecantMatrix.Root34.negative

end Erdos1045.Secant.Order34
