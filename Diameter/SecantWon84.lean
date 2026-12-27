module

public import Diameter.Defs
public import Diameter.SecantClose84
public import Diameter.StationarySelected84

/-!
# Comparison at the selected stationary solution of order 84

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order84

open Stationary (points)
open Stationary.Order84 (root)

theorem root_winner :
    Word.GridWinner 42 root (priceL 268419072) (priceK 268419072) 0.02 0.10 :=
  winner Stationary.Order84.reference rfl

theorem sharp {z : Fin 84 → ℂ}
    (h : Localized (Word.canonical 42) grid mid z
      (GridAngle.table 84).tau (GridAngle.table 84).delta
      (Word.angles 84) (Word.radii 84)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order84
