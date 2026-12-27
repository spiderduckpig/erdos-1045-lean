module

public import Diameter.Defs
public import Diameter.SecantClose54
public import Diameter.StationarySelected54

/-!
# Comparison at the selected stationary solution of order 54

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order54

open Stationary (points)
open Stationary.Order54 (root)

theorem root_winner :
    Word.GridWinner 27 root (priceL 261632) (priceK 261632) 0.02 0.10 :=
  winner Stationary.Order54.reference rfl

theorem sharp {z : Fin 54 → ℂ}
    (h : Localized (Word.canonical 27) grid mid z
      (GridAngle.table 54).tau (GridAngle.table 54).delta
      (Word.angles 54) (Word.radii 54)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order54
