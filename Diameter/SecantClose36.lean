module

public import Diameter.Defs
public import Diameter.SecantRootPrices36
public import Diameter.MatrixRoot36
public import Diameter.WordGridRegion

/-!
# The stationary comparison in the grid region at order 36
-/

@[expose] public section

namespace Erdos1045.Secant.Order36

open Stationary.Order36 (root)

theorem winner :
    Word.GridWinner 18 root (priceL 4032) (priceK 4032) 0.02 0.10 := by
  have hτ : (GridAngle.table (2 * 18)).tau = tau := by decide +kernel
  have hδ : (GridAngle.table (2 * 18)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [hτ, hδ]
  exact winner_of_negative SecantMatrix.Root36.negative

end Erdos1045.Secant.Order36
