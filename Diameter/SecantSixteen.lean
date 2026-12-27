module

public import Diameter.Defs
public import Diameter.SecantBridge16
public import Diameter.MatrixLoser16

/-!
# All twelve comparisons at order sixteen

The conclusion uses only the alignment and edge entropy estimates on
positively ordered optimizers in the centered Fourier gauge.
-/

@[expose] public section

namespace Erdos1045.Secant.Order16

open Stationary.Order16 (root)
open Stationary (points)

theorem negative {code : ℕ} (hc : code ∈ losing) : SecantMatrix.NegDef (form code) :=
  SecantMatrix.Loser16.negative hc (gap_le hc)

theorem excluded {code : ℕ} (hc : code ∈ losing) {z : Fin 16 → ℂ}
    (h : Region (Filters.word 8 code) z) : ¬ Optimal z := by
  obtain ⟨_, hf, ht⟩ := trial
  exact (exclusion hc (negative hc)).not_optimal h hf ht

theorem description (hl : Word.Localizes 8) :
    Word.Description (m := 8) (points root) :=
  description_of_negative hl (fun _ hc ↦ negative hc)

theorem optimal_iff (hl : Word.Localizes 8) (z : Fin 16 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 16), Word.Motion (z ∘ e) (points root) :=
  (description hl).unique z

theorem maximum
    (hl : ∀ z : Fin 16 → ℂ, Optimal z → BoundaryOrder z → Word.Gauge z →
      Cone.alignment z (regular 16) ≤ 0.1436 ∧ Perimeter.V z 1 1 ≤ 0.0829) :
    M 16 = ∏ i, ∏ j ∈ Finset.Iio i, ‖points root i - points root j‖ ^ 2 :=
  value_of_negative hl (fun _ hc ↦ negative hc)

end Erdos1045.Secant.Order16
