module

public import Diameter.Defs
public import Diameter.SecantGap28
public import Diameter.SecantRootPrices28
public import Diameter.MatrixRoot28
public import Diameter.MatrixLoser28
public import Diameter.WordGridRegion
import Diameter.BuildAfterStationaryAngles122

/-!
# Individual comparisons at order 28

The winning case uses the actual isolated stationary root. Each losing
case uses the closed regular lift and the explicit trial lower bound.
-/

@[expose] public section

namespace Erdos1045.Secant.Order28

open Stationary.Order28 (root)
open SecantMatrix.Loser28 (lam)

theorem winner : Word.GridWinner 14 root (priceL 480) (priceK 480) 0.02 0.10 := by
  have hτ : (GridAngle.table 28).tau = tau := by decide +kernel
  have hδ : (GridAngle.table 28).delta = delta := by decide +kernel
  change Winner (Word.canonical 14) root (priceL 480) (priceK 480)
    Price.Family.B Price.Family.U (GridAngle.table 28).tau (GridAngle.table 28).delta 0.02 0.10
  rw [hτ, hδ]
  exact winner_of_negative SecantMatrix.Root28.negative

theorem negative {code : ℕ} (hc : code ∈ losing) :
    SecantMatrix.NegDef (losingMatrix (Filters.word 14 code)
      (reference (Filters.word 14 code)) (priceL code) (priceK code) (lam code) target tau delta) :=
  SecantMatrix.Loser28.negative hc (gap_le hc)

theorem loser {code : ℕ} (hc : code ∈ losing) : Word.GridLoser 14 code := by
  have hτ : (GridAngle.table 28).tau = tau := by decide +kernel
  have hδ : (GridAngle.table 28).delta = delta := by decide +kernel
  change Word.Loser (Filters.word 14 code) Price.Family.B Price.Family.U
    (GridAngle.table 28).tau (GridAngle.table 28).delta
  rw [hτ, hδ]
  obtain ⟨z, hf, ht⟩ := trial
  exact ⟨_, _, _, _, _, z, exclusion_of_negative hc (negative hc), hf, ht⟩

end Erdos1045.Secant.Order28
