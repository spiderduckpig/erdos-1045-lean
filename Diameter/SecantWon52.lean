module

public import Diameter.Defs
public import Diameter.SecantClose52
public import Diameter.StationarySelected52

/-!
# Comparison at the selected stationary solution of order 52

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order52

open Stationary (points)
open Stationary.Order52 (root)

theorem root_winner :
    Word.GridWinner 26 root (priceL 130560) (priceK 130560) 0.02 0.10 :=
  winner Stationary.Order52.reference rfl

theorem sharp {z : Fin 52 → ℂ}
    (h : Localized (Word.canonical 26) grid mid z
      (GridAngle.table 52).tau (GridAngle.table 52).delta
      (Word.angles 52) (Word.radii 52)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order52
