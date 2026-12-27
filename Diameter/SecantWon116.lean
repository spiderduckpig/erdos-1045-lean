module

public import Diameter.Defs
public import Diameter.SecantClose116
public import Diameter.StationarySelected116

/-!
# Comparison at the selected stationary solution of order 116

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order116

open Stationary (points)
open Stationary.Order116 (root)

theorem root_winner :
    Word.GridWinner 58 root (priceL 274877382656) (priceK 274877382656) 0.02 0.10 :=
  winner Stationary.Order116.reference rfl

theorem sharp {z : Fin 116 → ℂ}
    (h : Localized (Word.canonical 58) grid mid z
      (GridAngle.table 116).tau (GridAngle.table 116).delta
      (Word.angles 116) (Word.radii 116)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order116
