module

public import Diameter.Defs
public import Diameter.SecantGap26
public import Diameter.SecantRootPrices26
public import Diameter.MatrixRoot26
public import Diameter.MatrixLoser26
public import Diameter.WordGridRegion
import Diameter.BuildAfterSecantClose114

/-!
# Individual comparisons at order 26

The winning case uses the actual isolated stationary root. Each losing
case uses the closed regular lift and the explicit trial lower bound.
-/

@[expose] public section

namespace Erdos1045.Secant.Order26

open Stationary.Order26 (root)
open SecantMatrix.Loser26 (lam)

theorem winner : Word.GridWinner 13 root (priceL 240) (priceK 240) 0.02 0.10 := by
  have hτ : (GridAngle.table 26).tau = tau := by decide +kernel
  have hδ : (GridAngle.table 26).delta = delta := by decide +kernel
  change Winner (Word.canonical 13) root (priceL 240) (priceK 240)
    Price.Family.B Price.Family.U (GridAngle.table 26).tau (GridAngle.table 26).delta 0.02 0.10
  rw [hτ, hδ]
  exact winner_of_negative SecantMatrix.Root26.negative

theorem negative {code : ℕ} (hc : code ∈ losing) :
    SecantMatrix.NegDef (losingMatrix (Filters.word 13 code)
      (reference (Filters.word 13 code)) (priceL code) (priceK code) (lam code) target tau delta) :=
  SecantMatrix.Loser26.negative hc (gap_le hc)

theorem loser {code : ℕ} (hc : code ∈ losing) : Word.GridLoser 13 code := by
  have hτ : (GridAngle.table 26).tau = tau := by decide +kernel
  have hδ : (GridAngle.table 26).delta = delta := by decide +kernel
  change Word.Loser (Filters.word 13 code) Price.Family.B Price.Family.U
    (GridAngle.table 26).tau (GridAngle.table 26).delta
  rw [hτ, hδ]
  obtain ⟨z, hf, ht⟩ := trial
  exact ⟨_, _, _, _, _, z, exclusion_of_negative hc (negative hc), hf, ht⟩

end Erdos1045.Secant.Order26
