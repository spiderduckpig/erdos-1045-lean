module

public import Diameter.Defs
public import Diameter.SecantClose102
public import Diameter.StationarySelected102

/-!
# Comparison at the selected stationary solution of order 102

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order102

open Stationary (points)
open Stationary.Order102 (root)

theorem root_winner :
    Word.GridWinner 51 root (priceL 17179738112) (priceK 17179738112) 0.02 0.10 :=
  winner Stationary.Order102.reference rfl

theorem sharp {z : Fin 102 → ℂ}
    (h : Localized (Word.canonical 51) grid mid z
      (GridAngle.table 102).tau (GridAngle.table 102).delta
      (Word.angles 102) (Word.radii 102)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order102
