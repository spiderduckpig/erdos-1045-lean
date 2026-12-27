module

public import Diameter.Defs
public import Diameter.SecantClose70
public import Diameter.StationarySelected70

/-!
# Comparison at the selected stationary solution of order 70

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order70

open Stationary (points)
open Stationary.Order70 (root)

theorem root_winner :
    Word.GridWinner 35 root (priceL 8384512) (priceK 8384512) 0.02 0.10 :=
  winner Stationary.Order70.reference rfl

theorem sharp {z : Fin 70 → ℂ}
    (h : Localized (Word.canonical 35) grid mid z
      (GridAngle.table 70).tau (GridAngle.table 70).delta
      (Word.angles 70) (Word.radii 70)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order70
