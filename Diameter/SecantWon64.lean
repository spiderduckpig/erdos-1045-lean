module

public import Diameter.Defs
public import Diameter.SecantClose64
public import Diameter.StationarySelected64

/-!
# Comparison at the selected stationary solution of order 64

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order64

open Stationary (points)
open Stationary.Order64 (root)

theorem root_winner :
    Word.GridWinner 32 root (priceL 2095104) (priceK 2095104) 0.02 0.10 :=
  winner Stationary.Order64.reference rfl

theorem sharp {z : Fin 64 → ℂ}
    (h : Localized (Word.canonical 32) grid mid z
      (GridAngle.table 64).tau (GridAngle.table 64).delta
      (Word.angles 64) (Word.radii 64)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order64
