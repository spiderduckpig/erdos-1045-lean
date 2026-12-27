module

public import Diameter.Defs
public import Diameter.SecantClose96
public import Diameter.StationarySelected96

/-!
# Comparison at the selected stationary solution of order 96

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order96

open Stationary (points)
open Stationary.Order96 (root)

theorem root_winner :
    Word.GridWinner 48 root (priceL 4294901760) (priceK 4294901760) 0.02 0.10 :=
  winner Stationary.Order96.reference rfl

theorem sharp {z : Fin 96 → ℂ}
    (h : Localized (Word.canonical 48) grid mid z
      (GridAngle.table 96).tau (GridAngle.table 96).delta
      (Word.angles 96) (Word.radii 96)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order96
