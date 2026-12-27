module

public import Diameter.Defs
public import Diameter.SecantGap32
public import Diameter.SecantRootPrices32
public import Diameter.MatrixRoot32
public import Diameter.MatrixLoser32
public import Diameter.WordGridRegion
import Diameter.BuildGroup0424

/-!
# Individual comparisons at order 32

The winning case uses the actual isolated stationary root. Each losing
case uses the closed regular lift and the explicit trial lower bound.
-/

@[expose] public section

namespace Erdos1045.Secant.Order32

open Stationary.Order32 (root)
open SecantMatrix.Loser32 (lam)

theorem winner : Word.GridWinner 16 root (priceL 992) (priceK 992) 0.02 0.10 := by
  have hτ : (GridAngle.table 32).tau = tau := by decide +kernel
  have hδ : (GridAngle.table 32).delta = delta := by decide +kernel
  change Winner (Word.canonical 16) root (priceL 992) (priceK 992)
    Price.Family.B Price.Family.U (GridAngle.table 32).tau (GridAngle.table 32).delta 0.02 0.10
  rw [hτ, hδ]
  exact winner_of_negative SecantMatrix.Root32.negative

theorem negative {code : ℕ} (hc : code ∈ losing) :
    SecantMatrix.NegDef (losingMatrix (Filters.word 16 code)
      (reference (Filters.word 16 code)) (priceL code) (priceK code) (lam code) target tau delta) :=
  SecantMatrix.Loser32.negative hc (gap_le hc)

theorem loser {code : ℕ} (hc : code ∈ losing) : Word.GridLoser 16 code := by
  have hτ : (GridAngle.table 32).tau = tau := by decide +kernel
  have hδ : (GridAngle.table 32).delta = delta := by decide +kernel
  change Word.Loser (Filters.word 16 code) Price.Family.B Price.Family.U
    (GridAngle.table 32).tau (GridAngle.table 32).delta
  rw [hτ, hδ]
  obtain ⟨z, hf, ht⟩ := trial
  exact ⟨_, _, _, _, _, z, exclusion_of_negative hc (negative hc), hf, ht⟩

end Erdos1045.Secant.Order32
