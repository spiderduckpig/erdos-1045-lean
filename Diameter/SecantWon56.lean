module

public import Diameter.Defs
public import Diameter.SecantClose56
public import Diameter.StationarySelected56

/-!
# Comparison at the selected stationary solution of order 56

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order56

open Stationary (points)
open Stationary.Order56 (root)

theorem root_winner :
    Word.GridWinner 28 root (priceL 261632) (priceK 261632) 0.02 0.10 :=
  winner Stationary.Order56.reference rfl

theorem sharp {z : Fin 56 → ℂ}
    (h : Localized (Word.canonical 28) grid mid z
      (GridAngle.table 56).tau (GridAngle.table 56).delta
      (Word.angles 56) (Word.radii 56)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order56
