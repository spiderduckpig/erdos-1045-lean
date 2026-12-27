module

public import Diameter.Defs
public import Diameter.SecantClose58
public import Diameter.StationarySelected58

/-!
# Comparison at the selected stationary solution of order 58

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order58

open Stationary (points)
open Stationary.Order58 (root)

theorem root_winner :
    Word.GridWinner 29 root (priceL 523264) (priceK 523264) 0.02 0.10 :=
  winner Stationary.Order58.reference rfl

theorem sharp {z : Fin 58 → ℂ}
    (h : Localized (Word.canonical 29) grid mid z
      (GridAngle.table 58).tau (GridAngle.table 58).delta
      (Word.angles 58) (Word.radii 58)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order58
