module

public import Diameter.Defs
public import Diameter.SecantClose66
public import Diameter.StationarySelected66

/-!
# Comparison at the selected stationary solution of order 66

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order66

open Stationary (points)
open Stationary.Order66 (root)

theorem root_winner :
    Word.GridWinner 33 root (priceL 4192256) (priceK 4192256) 0.02 0.10 :=
  winner Stationary.Order66.reference rfl

theorem sharp {z : Fin 66 → ℂ}
    (h : Localized (Word.canonical 33) grid mid z
      (GridAngle.table 66).tau (GridAngle.table 66).delta
      (Word.angles 66) (Word.radii 66)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order66
