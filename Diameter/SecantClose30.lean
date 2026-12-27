module

public import Diameter.Defs
public import Diameter.SecantGap30
public import Diameter.SecantRootPrices30
public import Diameter.MatrixRoot30
public import Diameter.MatrixLoser30
public import Diameter.WordGridRegion

/-!
# Individual comparisons at order 30

The winning case uses the actual isolated stationary root. Each losing
case uses the closed regular lift and the explicit trial lower bound.
-/

@[expose] public section

namespace Erdos1045.Secant.Order30

open Stationary.Order30 (root)
open SecantMatrix.Loser30 (lam)

theorem winner : Word.GridWinner 15 root (priceL 992) (priceK 992) 0.02 0.10 := by
  have hτ : (GridAngle.table 30).tau = tau := by decide +kernel
  have hδ : (GridAngle.table 30).delta = delta := by decide +kernel
  change Winner (Word.canonical 15) root (priceL 992) (priceK 992)
    Price.Family.B Price.Family.U (GridAngle.table 30).tau (GridAngle.table 30).delta 0.02 0.10
  rw [hτ, hδ]
  exact winner_of_negative SecantMatrix.Root30.negative

theorem negative {code : ℕ} (hc : code ∈ losing) :
    SecantMatrix.NegDef (losingMatrix (Filters.word 15 code)
      (reference (Filters.word 15 code)) (priceL code) (priceK code) (lam code) target tau delta) :=
  SecantMatrix.Loser30.negative hc (gap_le hc)

theorem loser {code : ℕ} (hc : code ∈ losing) : Word.GridLoser 15 code := by
  have hτ : (GridAngle.table 30).tau = tau := by decide +kernel
  have hδ : (GridAngle.table 30).delta = delta := by decide +kernel
  change Word.Loser (Filters.word 15 code) Price.Family.B Price.Family.U
    (GridAngle.table 30).tau (GridAngle.table 30).delta
  rw [hτ, hδ]
  obtain ⟨z, hf, ht⟩ := trial
  exact ⟨_, _, _, _, _, z, exclusion_of_negative hc (negative hc), hf, ht⟩

end Erdos1045.Secant.Order30
