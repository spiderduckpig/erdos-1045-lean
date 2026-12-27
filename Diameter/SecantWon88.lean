module

public import Diameter.Defs
public import Diameter.SecantClose88
public import Diameter.StationarySelected88

/-!
# Comparison at the selected stationary solution of order 88

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order88

open Stationary (points)
open Stationary.Order88 (root)

theorem root_winner :
    Word.GridWinner 44 root (priceL 536838144) (priceK 536838144) 0.02 0.10 :=
  winner Stationary.Order88.reference rfl

theorem sharp {z : Fin 88 → ℂ}
    (h : Localized (Word.canonical 44) grid mid z
      (GridAngle.table 88).tau (GridAngle.table 88).delta
      (Word.angles 88) (Word.radii 88)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order88
