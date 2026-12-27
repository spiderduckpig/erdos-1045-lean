module

public import Diameter.Defs
public import Diameter.SecantClose50
public import Diameter.StationarySelected50

/-!
# Comparison at the selected stationary solution of order 50

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order50

open Stationary (points)
open Stationary.Order50 (root)

theorem root_winner :
    Word.GridWinner 25 root (priceL 65280) (priceK 65280) 0.02 0.10 :=
  winner Stationary.Order50.reference rfl

theorem sharp {z : Fin 50 → ℂ}
    (h : Localized (Word.canonical 25) grid mid z
      (GridAngle.table 50).tau (GridAngle.table 50).delta
      (Word.angles 50) (Word.radii 50)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order50
