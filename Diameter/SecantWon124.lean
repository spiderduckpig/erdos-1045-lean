module

public import Diameter.Defs
public import Diameter.SecantClose124
public import Diameter.StationarySelected124

/-!
# Comparison at the selected stationary solution of order 124

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order124

open Stationary (points)
open Stationary.Order124 (root)

theorem root_winner :
    Word.GridWinner 62 root (priceL 2199021158400) (priceK 2199021158400) 0.02 0.10 :=
  winner Stationary.Order124.reference rfl

theorem sharp {z : Fin 124 → ℂ}
    (h : Localized (Word.canonical 62) grid mid z
      (GridAngle.table 124).tau (GridAngle.table 124).delta
      (Word.angles 124) (Word.radii 124)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order124
