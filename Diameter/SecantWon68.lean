module

public import Diameter.Defs
public import Diameter.SecantClose68
public import Diameter.StationarySelected68

/-!
# Comparison at the selected stationary solution of order 68

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order68

open Stationary (points)
open Stationary.Order68 (root)

theorem root_winner :
    Word.GridWinner 34 root (priceL 4192256) (priceK 4192256) 0.02 0.10 :=
  winner Stationary.Order68.reference rfl

theorem sharp {z : Fin 68 → ℂ}
    (h : Localized (Word.canonical 34) grid mid z
      (GridAngle.table 68).tau (GridAngle.table 68).delta
      (Word.angles 68) (Word.radii 68)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order68
