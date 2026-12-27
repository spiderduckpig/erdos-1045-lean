module

public import Diameter.Defs
public import Diameter.SecantClose120
public import Diameter.StationarySelected120

/-!
# Comparison at the selected stationary solution of order 120

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order120

open Stationary (points)
open Stationary.Order120 (root)

theorem root_winner :
    Word.GridWinner 60 root (priceL 1099510579200) (priceK 1099510579200) 0.02 0.10 :=
  winner Stationary.Order120.reference rfl

theorem sharp {z : Fin 120 → ℂ}
    (h : Localized (Word.canonical 60) grid mid z
      (GridAngle.table 120).tau (GridAngle.table 120).delta
      (Word.angles 120) (Word.radii 120)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order120
