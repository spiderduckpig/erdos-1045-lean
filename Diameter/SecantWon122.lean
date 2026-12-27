module

public import Diameter.Defs
public import Diameter.SecantClose122
public import Diameter.StationarySelected122

/-!
# Comparison at the selected stationary solution of order 122

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order122

open Stationary (points)
open Stationary.Order122 (root)

theorem root_winner :
    Word.GridWinner 61 root (priceL 1099510579200) (priceK 1099510579200) 0.02 0.10 :=
  winner Stationary.Order122.reference rfl

theorem sharp {z : Fin 122 → ℂ}
    (h : Localized (Word.canonical 61) grid mid z
      (GridAngle.table 122).tau (GridAngle.table 122).delta
      (Word.angles 122) (Word.radii 122)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order122
