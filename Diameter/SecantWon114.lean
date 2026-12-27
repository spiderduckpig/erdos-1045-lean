module

public import Diameter.Defs
public import Diameter.SecantClose114
public import Diameter.StationarySelected114

/-!
# Comparison at the selected stationary solution of order 114

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order114

open Stationary (points)
open Stationary.Order114 (root)

theorem root_winner :
    Word.GridWinner 57 root (priceL 274877382656) (priceK 274877382656) 0.02 0.10 :=
  winner Stationary.Order114.reference rfl

theorem sharp {z : Fin 114 → ℂ}
    (h : Localized (Word.canonical 57) grid mid z
      (GridAngle.table 114).tau (GridAngle.table 114).delta
      (Word.angles 114) (Word.radii 114)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order114
