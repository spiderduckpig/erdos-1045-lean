module

public import Diameter.Defs
public import Diameter.SecantClose104
public import Diameter.StationarySelected104

/-!
# Comparison at the selected stationary solution of order 104

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order104

open Stationary (points)
open Stationary.Order104 (root)

theorem root_winner :
    Word.GridWinner 52 root (priceL 17179738112) (priceK 17179738112) 0.02 0.10 :=
  winner Stationary.Order104.reference rfl

theorem sharp {z : Fin 104 → ℂ}
    (h : Localized (Word.canonical 52) grid mid z
      (GridAngle.table 104).tau (GridAngle.table 104).delta
      (Word.angles 104) (Word.radii 104)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order104
