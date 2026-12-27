module

public import Diameter.Defs
public import Diameter.SecantClose62
public import Diameter.StationarySelected62

/-!
# Comparison at the selected stationary solution of order 62

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order62

open Stationary (points)
open Stationary.Order62 (root)

theorem root_winner :
    Word.GridWinner 31 root (priceL 1047552) (priceK 1047552) 0.02 0.10 :=
  winner Stationary.Order62.reference rfl

theorem sharp {z : Fin 62 → ℂ}
    (h : Localized (Word.canonical 31) grid mid z
      (GridAngle.table 62).tau (GridAngle.table 62).delta
      (Word.angles 62) (Word.radii 62)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order62
