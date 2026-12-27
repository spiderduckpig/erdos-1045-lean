module

public import Diameter.Defs
public import Diameter.SecantGap18
public import Diameter.SecantRootPrices18
public import Diameter.MatrixRoot18
public import Diameter.MatrixLoser18
public import Diameter.WordGridRegion
import Diameter.BuildAfterSecantClose88

/-!
# Individual comparisons at order 18

The winning case uses the actual isolated stationary root. Each losing
case uses the closed regular lift and the explicit trial lower bound.
-/

@[expose] public section

namespace Erdos1045.Secant.Order18

open Stationary.Order18 (root)
open SecantMatrix.Loser18 (lam)

theorem winner : Word.GridWinner 9 root (priceL 56) (priceK 56) 0.02 0.10 := by
  have hτ : (GridAngle.table 18).tau = tau := by decide +kernel
  have hδ : (GridAngle.table 18).delta = delta := by decide +kernel
  change Winner (Word.canonical 9) root (priceL 56) (priceK 56)
    Price.Family.B Price.Family.U (GridAngle.table 18).tau (GridAngle.table 18).delta 0.02 0.10
  rw [hτ, hδ]
  exact winner_of_negative SecantMatrix.Root18.negative

theorem negative {code : ℕ} (hc : code ∈ losing) :
    SecantMatrix.NegDef (losingMatrix (Filters.word 9 code)
      (reference (Filters.word 9 code)) (priceL code) (priceK code) (lam code) target tau delta) :=
  SecantMatrix.Loser18.negative hc (gap_le hc)

theorem loser {code : ℕ} (hc : code ∈ losing) : Word.GridLoser 9 code := by
  have hτ : (GridAngle.table 18).tau = tau := by decide +kernel
  have hδ : (GridAngle.table 18).delta = delta := by decide +kernel
  change Word.Loser (Filters.word 9 code) Price.Family.B Price.Family.U
    (GridAngle.table 18).tau (GridAngle.table 18).delta
  rw [hτ, hδ]
  obtain ⟨z, hf, ht⟩ := trial
  exact ⟨_, _, _, _, _, z, exclusion_of_negative hc (negative hc), hf, ht⟩

end Erdos1045.Secant.Order18
