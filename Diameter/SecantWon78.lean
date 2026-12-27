module

public import Diameter.Defs
public import Diameter.SecantClose78
public import Diameter.StationarySelected78

/-!
# Comparison at the selected stationary solution of order 78

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order78

open Stationary (points)
open Stationary.Order78 (root)

theorem root_winner :
    Word.GridWinner 39 root (priceL 67100672) (priceK 67100672) 0.02 0.10 :=
  winner Stationary.Order78.reference rfl

theorem sharp {z : Fin 78 → ℂ}
    (h : Localized (Word.canonical 39) grid mid z
      (GridAngle.table 78).tau (GridAngle.table 78).delta
      (Word.angles 78) (Word.radii 78)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order78
