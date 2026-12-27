module

public import Diameter.Defs
public import Diameter.SecantClose90
public import Diameter.StationarySelected90

/-!
# Comparison at the selected stationary solution of order 90

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order90

open Stationary (points)
open Stationary.Order90 (root)

theorem root_winner :
    Word.GridWinner 45 root (priceL 1073709056) (priceK 1073709056) 0.02 0.10 :=
  winner Stationary.Order90.reference rfl

theorem sharp {z : Fin 90 → ℂ}
    (h : Localized (Word.canonical 45) grid mid z
      (GridAngle.table 90).tau (GridAngle.table 90).delta
      (Word.angles 90) (Word.radii 90)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order90
