module

public import Diameter.Defs
public import Diameter.SecantClose48
public import Diameter.StationarySelected48

/-!
# Comparison at the selected stationary solution of order 48

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order48

open Stationary (points)
open Stationary.Order48 (root)

theorem root_winner :
    Word.GridWinner 24 root (priceL 65280) (priceK 65280) 0.02 0.10 :=
  winner Stationary.Order48.reference rfl

theorem sharp {z : Fin 48 → ℂ}
    (h : Localized (Word.canonical 24) grid mid z
      (GridAngle.table 48).tau (GridAngle.table 48).delta
      (Word.angles 48) (Word.radii 48)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order48
