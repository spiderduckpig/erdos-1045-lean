module

public import Diameter.FourierQuadratic
public import Diameter.ProjectionCone
public import Diameter.ProjectionConeTwo

/-!
# The edge multiplier and the exceptional second mode
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Finset Perimeter OddCase Projection

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

theorem coneKernel_eq (hn : 128 ≤ n) (z : Fin n → ℂ) :
    (coneKernel hn).cost z = ∑ h ∈ layers n, coneJ n h * covY z h := by
  have hv : (fun i ↦ (Cone.edgeImag z ((ZMod.finEquiv n).symm i) : ℂ)) =
      (fun i ↦ ((chord (cyclic z) 1 i).im : ℂ)) := by
    funext i
    obtain ⟨i,rfl⟩ := (ZMod.finEquiv n).surjective i
    rw [RingEquiv.symm_apply_apply, Cone.edgeImag, ← chord_cyclic, Nat.cast_one]
  rw [coneKernel_cost, sum_weighted_hat (fun i ↦ Cone.edgeImag z ((ZMod.finEquiv n).symm i))
    (coneJ n) (by simp [coneJ]) (fun _ hj ↦ coneJ_reflect hj), hv, ← mul_assoc,
    Finset.mul_sum]
  refine sum_congr rfl fun h _ ↦ ?_
  unfold covY edgeY imHat
  ring

/-- The factor one half in the second-mode correction is exactly the one
needed to absorb the opposite-chord estimate. -/
theorem coneRow_second_of (hn : 128 ≤ n) (he : Even n) (hf : Feasible z)
    (hq : coneQuad n 2 (covX z 2) (covY z 2) (covZ z 2) ≤
      coneJ n 2 * covY z 2 + rowX z 2 (n/2)/2) :
    coneRow z 2 ≤ coneJ n 2 * covY z 2 + Cone.deficit z ^ 2 / (2 * (n : ℝ)^2) := by
  have hh : 2 ∈ layers n := mem_layers.mpr ⟨by decide, by omega⟩
  rw [coneRow_quad (by omega) z le_rfl (by omega)]
  refine hq.trans (add_le_add le_rfl ?_)
  rw [show Cone.deficit z ^ 2 / (2 * (n : ℝ)^2) = Cone.deficit z ^ 2 / (n:ℝ)^2 / 2 by ring]
  exact div_le_div_of_nonneg_right (opposite_real (by omega) he hf hh) zero_le_two

theorem cone_cost_of (hn : 128 ≤ n) (hg : Word.Gauge z)
    (h₂ : coneRow z 2 ≤ coneJ n 2 * covY z 2 + Cone.deficit z ^ 2 / (2 * (n : ℝ)^2)) :
    Cone.projectionCost z ≤ (coneKernel hn).cost z + Cone.deficit z ^ 2 / (2 * (n : ℝ)^2) := by
  rw [coneKernel_eq]
  refine (projectionCost_le_rows (by omega) hg).trans ?_
  have hh : 2 ∈ layers n := mem_layers.mpr ⟨by decide, by omega⟩
  rw [← add_sum_erase _ _ hh, ← add_sum_erase _ (fun h ↦ coneJ n h * covY z h) hh,
    add_right_comm (coneJ n 2 * covY z 2)]
  refine add_le_add h₂ (sum_le_sum fun h hs ↦ ?_)
  obtain ⟨hne, ha⟩ := mem_erase.mp hs
  obtain ⟨hl,hu⟩ := mem_layers.mp ha
  rcases (show h = 1 ∨ 3 ≤ h by omega) with rfl|hlt
  · exact coneRow_first hn z
  exact coneRow_high hn z hlt hu

theorem coneRow_second (hn : 128 ≤ n) (he : Even n) (hf : Feasible z) :
    coneRow z 2 ≤ coneJ n 2 * covY z 2 + Cone.deficit z ^ 2 / (2 * (n : ℝ)^2) := by
  apply coneRow_second_of hn he hf
  rw [rowX, cov_eq]
  exact coneQuad_two hn he (covX_nonneg _ _) (covY_nonneg _ _) (covZ_sq_le _ _)

theorem cone_cost (hn : 128 ≤ n) (he : Even n) (hf : Feasible z) (hg : Word.Gauge z) :
    Cone.projectionCost z ≤ (coneKernel hn).cost z + Cone.deficit z ^ 2 / (2 * (n : ℝ)^2) :=
  cone_cost_of hn hg (coneRow_second hn he hf)

/-- The non-edge angular projection estimate including the entropy price
and the opposite-chord correction, for every even order at least 128. -/
theorem cone_projected (hn : 128 ≤ n) (he : Even n) (hf : Feasible z)
    (hi : Function.Injective z) (hg : Word.Gauge z) : Cone.Projected z :=
  (coneKernel hn).projected (by omega) hi (cone_cost hn he hf hg)

end Erdos1045.Spectral
