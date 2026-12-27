module

public import Diameter.Defs
public import Diameter.SecantGap16
public import Diameter.SecantOptimal16
public import Diameter.WordLocal16

/-!
# From the remaining sign tests and layer bounds to the global comparison
-/

@[expose] public section

namespace Erdos1045.Secant.Order16

open Stationary.Order16 (root)
open SecantMatrix.Loser16 (lam)

noncomputable def form (code : ℕ) :=
  losingMatrix (Filters.word 8 code) (reference (Filters.word 8 code))
    (priceL code) (priceK code) (lam code) target tau delta

theorem exclusion {code : ℕ} (hc : code ∈ losing) (hn : SecantMatrix.NegDef (form code)) :
    Exclusion (Filters.word 8 code) (reference (Filters.word 8 code))
      (priceL code) (priceK code) capAngle capLength (lam code) target tau delta :=
  exclusion_of_negative hc hn

theorem loser {code : ℕ} (hc : code ∈ losing) (hn : SecantMatrix.NegDef (form code)) :
    Word.Loser (Filters.word 8 code) capAngle capLength tau delta := by
  obtain ⟨z, hf, ht⟩ := trial
  exact ⟨_, _, _, _, _, z, exclusion hc hn, hf, ht⟩

theorem description_of_negative (hl : Word.Localizes 8)
    (hn : ∀ code ∈ losing, SecantMatrix.NegDef (form code)) :
    Word.Description (m := 8) (Stationary.points root) := by
  apply Word.description_secant_small (by decide : 8 ≤ 8) (by decide : 8 ≤ 16)
    (Word.noLong16 hl) (Word.region16 hl) winner
  intro code hc
  exact loser hc (hn code hc)

theorem value_of_negative
    (hl : ∀ z : Fin 16 → ℂ, Optimal z → BoundaryOrder z → Word.Gauge z →
      Cone.alignment z (regular 16) ≤ 0.1436 ∧ Perimeter.V z 1 1 ≤ 0.0829)
    (hn : ∀ code ∈ losing, SecantMatrix.NegDef (form code)) :
    M 16 = ∏ i, ∏ j ∈ Finset.Iio i, ‖Stationary.points root i - Stationary.points root j‖ ^ 2 :=
  (description_of_negative (Word.localizes16_iff.mpr hl) hn).value.trans (Δ_eq_prod _)

end Erdos1045.Secant.Order16
