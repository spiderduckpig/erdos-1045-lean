module

public import Diameter.WordRegion
import Diameter.BuildAfterFrozenLogBound

/-!
# The angle, radius and rotation bounds of the finite grid
-/

@[expose] public section

namespace Erdos1045.Word

open GridAngle

abbrev GridRegion (m : ℕ) [NeZero m] : Prop :=
  Region m (angles (2 * m)) (radii (2 * m)) (table (2 * m)).tau (table (2 * m)).delta

abbrev GridLoser (m x : ℕ) [NeZero m] : Prop :=
  Loser (Filters.word m x) (angles (2 * m)) (radii (2 * m))
    (table (2 * m)).tau (table (2 * m)).delta

abbrev GridWinner (m : ℕ) [NeZero m] (y : Stationary.State (2 * m))
    (L K : Secant.PairArray (2 * m)) (a₀ v : ℝ) : Prop :=
  Secant.Winner (canonical m) y L K (angles (2 * m)) (radii (2 * m))
    (table (2 * m)).tau (table (2 * m)).delta a₀ v

end Erdos1045.Word
