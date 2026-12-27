module

public import Diameter.Defs
public import Diameter.SecantGap24
public import Diameter.SecantRootPrices24
public import Diameter.MatrixRoot24
public import Diameter.MatrixLoser24
public import Diameter.WordGridRegion
import Diameter.BuildAfterStationarySelected116

/-!
# Individual comparisons at order 24

The winning case uses the actual isolated stationary root. Each losing
case uses the closed regular lift and the explicit trial lower bound.
-/

@[expose] public section

namespace Erdos1045.Secant.Order24

open Stationary.Order24 (root)
open SecantMatrix.Loser24 (lam)

theorem winner : Word.GridWinner 12 root (priceL 240) (priceK 240) 0.02 0.10 := by
  have hτ : (GridAngle.table 24).tau = tau := by decide +kernel
  have hδ : (GridAngle.table 24).delta = delta := by decide +kernel
  change Winner (Word.canonical 12) root (priceL 240) (priceK 240)
    Price.Family.B Price.Family.U (GridAngle.table 24).tau (GridAngle.table 24).delta 0.02 0.10
  rw [hτ, hδ]
  exact winner_of_negative SecantMatrix.Root24.negative

theorem negative {code : ℕ} (hc : code ∈ losing) :
    SecantMatrix.NegDef (losingMatrix (Filters.word 12 code)
      (reference (Filters.word 12 code)) (priceL code) (priceK code) (lam code) target tau delta) :=
  SecantMatrix.Loser24.negative hc (gap_le hc)

theorem loser {code : ℕ} (hc : code ∈ losing) : Word.GridLoser 12 code := by
  have hτ : (GridAngle.table 24).tau = tau := by decide +kernel
  have hδ : (GridAngle.table 24).delta = delta := by decide +kernel
  change Word.Loser (Filters.word 12 code) Price.Family.B Price.Family.U
    (GridAngle.table 24).tau (GridAngle.table 24).delta
  rw [hτ, hδ]
  obtain ⟨z, hf, ht⟩ := trial
  exact ⟨_, _, _, _, _, z, exclusion_of_negative hc (negative hc), hf, ht⟩

end Erdos1045.Secant.Order24
