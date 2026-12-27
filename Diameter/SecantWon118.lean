module

public import Diameter.Defs
public import Diameter.SecantClose118
public import Diameter.StationarySelected118

/-!
# Comparison at the selected stationary solution of order 118

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order118

open Stationary (points)
open Stationary.Order118 (root)

theorem root_winner :
    Word.GridWinner 59 root (priceL 549754765312) (priceK 549754765312) 0.02 0.10 :=
  winner Stationary.Order118.reference rfl

theorem sharp {z : Fin 118 → ℂ}
    (h : Localized (Word.canonical 59) grid mid z
      (GridAngle.table 118).tau (GridAngle.table 118).delta
      (Word.angles 118) (Word.radii 118)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order118
