module

public import Diameter.Defs
public import Diameter.SecantClose94
public import Diameter.StationarySelected94

/-!
# Comparison at the selected stationary solution of order 94

The root and its comparison certificate have no free parameters.
The competitor is expressed in the fixed ordering and gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order94

open Stationary (points)
open Stationary.Order94 (root)

theorem root_winner :
    Word.GridWinner 47 root (priceL 2147418112) (priceK 2147418112) 0.02 0.10 :=
  winner Stationary.Order94.reference rfl

theorem sharp {z : Fin 94 → ℂ}
    (h : Localized (Word.canonical 47) grid mid z
      (GridAngle.table 94).tau (GridAngle.table 94).delta
      (Word.angles 94) (Word.radii 94)) :
    Δ z ≤ Δ (points root) ∧ (Δ z = Δ (points root) ↔ z = points root) :=
  ⟨Winner.bound root_winner h,
    fun he ↦ Winner.eq_of_ge root_winner h he.ge, congrArg Δ⟩

end Erdos1045.Secant.Order94
