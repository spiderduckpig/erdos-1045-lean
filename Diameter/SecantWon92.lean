module

public import Diameter.Defs
public import Diameter.SecantClose92
public import Diameter.StationarySelected92

/-!
# Comparison at the selected stationary solution of order 92

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order92

open Stationary (points)
open Stationary.Order92 (root)

theorem root_winner :
    Word.GridWinner 46 root (priceL 1073709056) (priceK 1073709056) 0.02 0.10 :=
  winner Stationary.Order92.reference rfl

theorem sharp {z : Fin 92 → ℂ}
    (h : Localized (Word.canonical 46) grid mid z
      (GridAngle.table 92).tau (GridAngle.table 92).delta
      (Word.angles 92) (Word.radii 92)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order92
