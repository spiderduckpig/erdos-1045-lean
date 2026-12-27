module

public import Diameter.Defs
public import Diameter.SecantClose112
public import Diameter.StationarySelected112

/-!
# Comparison at the selected stationary solution of order 112

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order112

open Stationary (points)
open Stationary.Order112 (root)

theorem root_winner :
    Word.GridWinner 56 root (priceL 137438429184) (priceK 137438429184) 0.02 0.10 :=
  winner Stationary.Order112.reference rfl

theorem sharp {z : Fin 112 → ℂ}
    (h : Localized (Word.canonical 56) grid mid z
      (GridAngle.table 112).tau (GridAngle.table 112).delta
      (Word.angles 112) (Word.radii 112)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order112
