module

public import Diameter.Defs
public import Diameter.SecantClose72
public import Diameter.StationarySelected72

/-!
# Comparison at the selected stationary solution of order 72

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order72

open Stationary (points)
open Stationary.Order72 (root)

theorem root_winner :
    Word.GridWinner 36 root (priceL 16773120) (priceK 16773120) 0.02 0.10 :=
  winner Stationary.Order72.reference rfl

theorem sharp {z : Fin 72 → ℂ}
    (h : Localized (Word.canonical 36) grid mid z
      (GridAngle.table 72).tau (GridAngle.table 72).delta
      (Word.angles 72) (Word.radii 72)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order72
