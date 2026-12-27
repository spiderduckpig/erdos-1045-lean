module

public import Diameter.Defs
public import Diameter.SecantClose82
public import Diameter.StationarySelected82

/-!
# Comparison at the selected stationary solution of order 82

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order82

open Stationary (points)
open Stationary.Order82 (root)

theorem root_winner :
    Word.GridWinner 41 root (priceL 134201344) (priceK 134201344) 0.02 0.10 :=
  winner Stationary.Order82.reference rfl

theorem sharp {z : Fin 82 → ℂ}
    (h : Localized (Word.canonical 41) grid mid z
      (GridAngle.table 82).tau (GridAngle.table 82).delta
      (Word.angles 82) (Word.radii 82)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order82
