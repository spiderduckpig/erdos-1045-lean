module

public import Diameter.Defs
public import Diameter.SecantClose98
public import Diameter.StationarySelected98

/-!
# Comparison at the selected stationary solution of order 98

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order98

open Stationary (points)
open Stationary.Order98 (root)

theorem root_winner :
    Word.GridWinner 49 root (priceL 4294901760) (priceK 4294901760) 0.02 0.10 :=
  winner Stationary.Order98.reference rfl

theorem sharp {z : Fin 98 → ℂ}
    (h : Localized (Word.canonical 49) grid mid z
      (GridAngle.table 98).tau (GridAngle.table 98).delta
      (Word.angles 98) (Word.radii 98)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order98
