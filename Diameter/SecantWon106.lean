module

public import Diameter.Defs
public import Diameter.SecantClose106
public import Diameter.StationarySelected106

/-!
# Comparison at the selected stationary solution of order 106

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order106

open Stationary (points)
open Stationary.Order106 (root)

theorem root_winner :
    Word.GridWinner 53 root (priceL 34359476224) (priceK 34359476224) 0.02 0.10 :=
  winner Stationary.Order106.reference rfl

theorem sharp {z : Fin 106 → ℂ}
    (h : Localized (Word.canonical 53) grid mid z
      (GridAngle.table 106).tau (GridAngle.table 106).delta
      (Word.angles 106) (Word.radii 106)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order106
