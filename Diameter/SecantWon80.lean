module

public import Diameter.Defs
public import Diameter.SecantClose80
public import Diameter.StationarySelected80

/-!
# Comparison at the selected stationary solution of order 80

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order80

open Stationary (points)
open Stationary.Order80 (root)

theorem root_winner :
    Word.GridWinner 40 root (priceL 67100672) (priceK 67100672) 0.02 0.10 :=
  winner Stationary.Order80.reference rfl

theorem sharp {z : Fin 80 → ℂ}
    (h : Localized (Word.canonical 40) grid mid z
      (GridAngle.table 80).tau (GridAngle.table 80).delta
      (Word.angles 80) (Word.radii 80)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order80
