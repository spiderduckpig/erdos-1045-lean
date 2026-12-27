module

public import Diameter.Defs
public import Diameter.SecantClose108
public import Diameter.StationarySelected108

/-!
# Comparison at the selected stationary solution of order 108

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order108

open Stationary (points)
open Stationary.Order108 (root)

theorem root_winner :
    Word.GridWinner 54 root (priceL 68719214592) (priceK 68719214592) 0.02 0.10 :=
  winner Stationary.Order108.reference rfl

theorem sharp {z : Fin 108 → ℂ}
    (h : Localized (Word.canonical 54) grid mid z
      (GridAngle.table 108).tau (GridAngle.table 108).delta
      (Word.angles 108) (Word.radii 108)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order108
