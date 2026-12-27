module

public import Diameter.Defs
public import Diameter.SecantClose126
public import Diameter.StationarySelected126

/-!
# Comparison at the selected stationary solution of order 126

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order126

open Stationary (points)
open Stationary.Order126 (root)

theorem root_winner :
    Word.GridWinner 63 root (priceL 4398044413952) (priceK 4398044413952) 0.02 0.10 :=
  winner Stationary.Order126.reference rfl

theorem sharp {z : Fin 126 → ℂ}
    (h : Localized (Word.canonical 63) grid mid z
      (GridAngle.table 126).tau (GridAngle.table 126).delta
      (Word.angles 126) (Word.radii 126)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order126
