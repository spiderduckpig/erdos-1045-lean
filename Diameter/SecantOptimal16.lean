module

public import Diameter.Defs
public import Diameter.SecantWinner16
public import Diameter.MatrixRoot16

/-!
# Sharp comparison and equality at order sixteen

The isolated stationary point is feasible. Every different configuration
in the prescribed order, frame, angular sectors and chord bounds has a
strictly smaller product.
-/

@[expose] public section

namespace Erdos1045.Secant.Order16

open Stationary.Order16 (root)
open Stationary (points)

theorem winner :
    Winner (Word.canonical 8) root (priceL 24) (priceK 24) capAngle capLength
      tau delta 0.02 0.10 :=
  winner_of_negative SecantMatrix.Root16.negative

variable {z : Fin 16 → ℂ}

theorem strict (h : Region (Word.canonical 8) z) (hne : z ≠ points root) :
    Δ z < Δ (points root) :=
  winner.strict h hne

theorem le_root (h : Region (Word.canonical 8) z) :
    Δ z ≤ Δ (points root) :=
  winner.bound h

theorem eq_iff (h : Region (Word.canonical 8) z) :
    Δ z = Δ (points root) ↔ z = points root :=
  ⟨fun he ↦ winner.eq_of_ge h he.ge, congrArg Δ⟩

theorem eq_of_optimal (h : Region (Word.canonical 8) z) (hz : Optimal z) :
    z = points root :=
  winner.eq_of_optimal h hz

theorem value (h : Region (Word.canonical 8) z) (hz : Optimal z) :
    M 16 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  winner.value h hz

end Erdos1045.Secant.Order16
