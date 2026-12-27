module

public import Diameter.Defs
public import Diameter.SecantClose74
public import Diameter.StationarySelected74

/-!
# Comparison at the selected stationary solution of order 74

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order74

open Stationary (points)
open Stationary.Order74 (root)

theorem root_winner :
    Word.GridWinner 37 root (priceL 16773120) (priceK 16773120) 0.02 0.10 :=
  winner Stationary.Order74.reference rfl

theorem sharp {z : Fin 74 → ℂ}
    (h : Localized (Word.canonical 37) grid mid z
      (GridAngle.table 74).tau (GridAngle.table 74).delta
      (Word.angles 74) (Word.radii 74)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order74
