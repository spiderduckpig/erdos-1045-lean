module

public import Diameter.Defs
public import Diameter.SecantClose86
public import Diameter.StationarySelected86

/-!
# Comparison at the selected stationary solution of order 86

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order86

open Stationary (points)
open Stationary.Order86 (root)

theorem root_winner :
    Word.GridWinner 43 root (priceL 268419072) (priceK 268419072) 0.02 0.10 :=
  winner Stationary.Order86.reference rfl

theorem sharp {z : Fin 86 → ℂ}
    (h : Localized (Word.canonical 43) grid mid z
      (GridAngle.table 86).tau (GridAngle.table 86).delta
      (Word.angles 86) (Word.radii 86)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order86
