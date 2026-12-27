module

public import Diameter.Defs
public import Diameter.SecantClose60
public import Diameter.StationarySelected60

/-!
# Comparison at the selected stationary solution of order 60

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order60

open Stationary (points)
open Stationary.Order60 (root)

theorem root_winner :
    Word.GridWinner 30 root (priceL 1047552) (priceK 1047552) 0.02 0.10 :=
  winner Stationary.Order60.reference rfl

theorem sharp {z : Fin 60 → ℂ}
    (h : Localized (Word.canonical 30) grid mid z
      (GridAngle.table 60).tau (GridAngle.table 60).delta
      (Word.angles 60) (Word.radii 60)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order60
