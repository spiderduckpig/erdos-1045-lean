module

public import Diameter.Defs
public import Diameter.SecantClose100
public import Diameter.StationarySelected100

/-!
# Comparison at the selected stationary solution of order 100

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order100

open Stationary (points)
open Stationary.Order100 (root)

theorem root_winner :
    Word.GridWinner 50 root (priceL 8589803520) (priceK 8589803520) 0.02 0.10 :=
  winner Stationary.Order100.reference rfl

theorem sharp {z : Fin 100 → ℂ}
    (h : Localized (Word.canonical 50) grid mid z
      (GridAngle.table 100).tau (GridAngle.table 100).delta
      (Word.angles 100) (Word.radii 100)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order100
