module

public import Diameter.Defs
public import Diameter.SecantClose110
public import Diameter.StationarySelected110

/-!
# Comparison at the selected stationary solution of order 110

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order110

open Stationary (points)
open Stationary.Order110 (root)

theorem root_winner :
    Word.GridWinner 55 root (priceL 68719214592) (priceK 68719214592) 0.02 0.10 :=
  winner Stationary.Order110.reference rfl

theorem sharp {z : Fin 110 → ℂ}
    (h : Localized (Word.canonical 55) grid mid z
      (GridAngle.table 110).tau (GridAngle.table 110).delta
      (Word.angles 110) (Word.radii 110)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order110
