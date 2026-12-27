module

public import Diameter.Defs
public import Diameter.SecantClose76
public import Diameter.StationarySelected76

/-!
# Comparison at the selected stationary solution of order 76

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order76

open Stationary (points)
open Stationary.Order76 (root)

theorem root_winner :
    Word.GridWinner 38 root (priceL 33546240) (priceK 33546240) 0.02 0.10 :=
  winner Stationary.Order76.reference rfl

theorem sharp {z : Fin 76 → ℂ}
    (h : Localized (Word.canonical 38) grid mid z
      (GridAngle.table 76).tau (GridAngle.table 76).delta
      (Word.angles 76) (Word.radii 76)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order76
