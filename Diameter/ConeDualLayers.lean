module

public import Diameter.ConeDualScalar
public import Diameter.ConeDualMatrix
public import Diameter.OddChain

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.Dual

open Real Finset Perimeter

variable {n : ℕ} [NeZero n] {w : Dual} {z : Fin n → ℂ} {M : ℕ → ℝ} {μ : ℝ} {b : Bool}

theorem layer_expansion (hn : 4 ≤ n) (w : Dual) (z : Fin n → ℂ) (M : ℕ → ℝ) (b : Bool) :
    (∑ k ∈ layers n, w.layerTerm z M b k) =
    (∑ k ∈ layers n, w.signedLayer z k) + w.edge * angular z 1 +
    w.far * (realPart z (n/2) + imagPart z (n/2) - angular z (n/2)) +
    w.log * (∑ k ∈ layers n, mass n k * (V z 1 k - angular z k)) +
    (∑ k ∈ layers n, (w.splits.map (splitE n k)).sum * angular z k) -
    (∑ k ∈ layers n, (w.splits.map (splitT n k M)).sum * V z 1 k) -
    2 / (n:ℝ) * (if b then V z 1 1 else 0) := by
  have h₁ : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have hm : n/2 ∈ layers n := mem_layers.mpr ⟨by omega, le_rfl⟩
  have ht : ∑ k ∈ layers n, (if b = true ∧ k = 1 then 2 / (n:ℝ) else 0) * V z 1 k =
      2 / (n:ℝ) * (if b then V z 1 1 else 0) := by
    cases b <;> simp [ite_mul, h₁]
  have hj : ∑ k ∈ layers n, mass n k * (V z 1 k - angular z k) =
      (∑ k ∈ layers n, mass n k * V z 1 k) - ∑ k ∈ layers n, mass n k * angular z k := by
    simp only [mul_sub, sum_sub_distrib]
  simp only [layerTerm, signedLayer, x, i, e, t, add_mul, sub_mul, sum_add_distrib,
    sum_sub_distrib, ht, hj]
  simp only [ite_mul, zero_mul, sum_ite_eq', hm, h₁, ite_true, mul_assoc w.log, ← Finset.mul_sum]
  ring

/-- The layer block has positive cost and trades its signed second moments
against the perimeter, log, and last-layer inequalities. -/
theorem layer_bound (hn : 16 ≤ n) (he : Even n) (ho : BoundaryOrder z)
    (hi : Function.Injective z) (hf : Feasible z) (hw : w.Legal n)
    (hμ : μ ≤ logRatio z)
    (hM : ∀ j, 0 < j → j < n/2 → Simple (angle n j) (M j))
    (hs : 0 ≤ (n:ℝ)/2 * ∑ k ∈ layers n, w.layerTerm z M b k) :
    (if b then V z 1 1 else 0) ≤
    (n:ℝ)/2 * (∑ k ∈ layers n, w.signedLayer z k) +
    w.edge * (n:ℝ)^2 * ((cos (π / (2*n)))⁻¹ - 1) / 2 - w.log * μ / 2 +
    (w.edge - w.log * ((n:ℝ)-1) / n + w.far) * (deficit z / 2) := by
  have hn₀ : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have ht : (n:ℝ)/2 * (2 / (n:ℝ) * (if b then V z 1 1 else 0)) = (if b then V z 1 1 else 0) := by
    rw [← mul_assoc]
    field_simp
  have h₁ := mul_le_mul_of_nonneg_left (edge_le (by omega) ho hf) hw.edge
  have h₂ := mul_le_mul_of_nonneg_left (log_le (by omega) hi hμ) hw.log
  have h₃ := mul_le_mul_of_nonneg_left (far_le (by omega) he hf) hw.far
  have h₄ := mul_le_mul_of_nonneg_left (split_le hn ho hi hw hM)
    (show 0 ≤ (n:ℝ)/2 by positivity)
  rw [layer_expansion (by omega), mul_sub, ht] at hs
  rw [mul_div_assoc w.log ((n:ℝ)-1) (n:ℝ)]
  linarith only [hs, h₁, h₂, h₃, h₄]

end Erdos1045.Cone.Dual
