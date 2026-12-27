module

public import Diameter.ConeLayers
import Diameter.BuildAfterTailBend

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Finset Perimeter

variable {n : ℕ} [NeZero n]

/-- Squared deviations of lengths summed over unordered pairs. -/
def deviationSum (z : Fin n → ℂ) : ℝ :=
  ∑ k ∈ layers n, weight n k * ∑ i, (‖ratio z k i‖ - 1)^2

def reciprocalSum (z : Fin n → ℂ) : ℝ :=
  ∑ k ∈ layers n, weight n k * ∑ i, (‖ratio z k i‖ - 1)^2 / ‖ratio z k i‖

def sineSum (z : Fin n → ℂ) : ℝ :=
  ∑ k ∈ layers n, weight n k * ∑ i, sin (ratio z k i).arg ^ 2 / (k : ℝ)^2

def realSum (z : Fin n → ℂ) : ℝ :=
  ∑ k ∈ layers n, weight n k * realPart z k

def RadiusBounds (z : Fin n → ℂ) : Prop :=
  ∀ k ∈ layers n, ∀ i, 0.47 ≤ ‖ratio z k i‖ ∧ ‖ratio z k i‖ ≤ 1.8

end Erdos1045.Cone
