module

public import Diameter.ConeDualLayers
public import Diameter.ConeDualSums
import Diameter.BuildAfterStationaryBoundary

/-!
# A finite cone comparison without a spectral box price

For the smallest even orders the perimeter splits and the second harmonic
suffice. This form needs no bound on the score of an auxiliary sign word.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.Low

open Real Finset Perimeter _root_.Erdos1045.Cone.Dual

structure Certificate (n : ℕ) [NeZero n] (w : DualInput) (D₀ μ target : ℝ)
    (priorU : ℕ) (M : ℕ → ℝ) (ang : ℕ → ℕ) (b : Bool) : Prop where
  legal : w.Legal n
  empty : w.boxes = []
  angles : ∀ k ∈ layers n, ang k ≤ 314
  prices : ∀ j, 0 < j → j < n/2 → Simple (angle n j) (M j)
  scalar : ∀ k ∈ layers n, Scalar (w.real.x n k) (w.real.i n k) (w.real.e n k)
    (w.real.t n k M b) (capRadius n k priorU) (capHeight (ang k))
  matrix : ∀ h ∈ layers n, MatrixCheck n h (w.real.P n h 0) (w.real.Q n h 0) (w.real.R n h 0)
  total : 0 ≤ w.real.d n D₀ 0 b ∧ 0 ≤ w.real.zeta n ∧ w.real.total n μ 0 ≤ target

section
variable {n : ℕ} [NeZero n] {w : Dual} {z : Fin n → ℂ} {M : ℕ → ℝ} {μ : ℝ} {b : Bool}

private theorem apply_layers (hn : 8 ≤ n) (he : Even n) (ho : BoundaryOrder z)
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
  have h₁ := mul_le_mul_of_nonneg_left (Dual.edge_le (by omega) ho hf) hw.edge
  have h₂ := mul_le_mul_of_nonneg_left (Dual.log_le (by omega) hi hμ) hw.log
  have h₃ := mul_le_mul_of_nonneg_left (Dual.far_le (by omega) he hf) hw.far
  have h₄ := mul_le_mul_of_nonneg_left (split_le_general ho hi hw hM)
    (show 0 ≤ (n:ℝ)/2 by positivity)
  rw [layer_expansion (by omega), mul_sub, ht] at hs
  rw [mul_div_assoc w.log ((n:ℝ)-1) (n:ℝ)]
  linarith only [hs, h₁, h₂, h₃, h₄]

end

variable {m : ℕ} [NeZero m] {x z : Fin (2*m) → ℂ} {w : DualInput}
  {D₀ μ target : ℝ} {priorU : ℕ} {M : ℕ → ℝ} {ang : ℕ → ℕ} {b : Bool}

private theorem reflected (hm : 4 ≤ m) (ho : BoundaryOrder x)
    (hf : Feasible x) (hg : Word.Gauge x) :
    Spectral.cov x 2 1 (-1) / 2 + 0.81 * constantCost x ≤ 1.62 * (deficit x / 2) := by
  have h := reflected_bound (by omega) hf ho
  rw [Spectral.cov_two (by omega)]
  unfold constantCost
  have he := deficit_correction hg
  change ‖Spectral.hat (OddCase.cyclic x) (-1)‖ ^ 2 ≤
    0.81 * (1 - ‖Spectral.hat (OddCase.cyclic x) 1‖ ^ 2) at h
  linarith only [he, mul_le_mul_of_nonneg_left h (sq_nonneg ((2*m:ℕ):ℝ))]

set_option maxHeartbeats 800000 in
/-- All signed layer coefficients are eliminated by the covariance tests.
The remaining two nonnegative prices multiply the deficit and the constant mode. -/
theorem Certificate.bound (hc : Certificate (2*m) w D₀ μ target priorU M ang b)
    (hn : 8 ≤ 2*m) (ho : BoundaryOrder z) (hf : Feasible z) (hi : Function.Injective z)
    (hg : Word.Gauge z) (hd : deficit z ≤ D₀) (hμ : μ ≤ logRatio z)
    (hu : priorU ≠ 0 → V z 1 1 ≤ (priorU:ℝ)/10000)
    (ha : ∀ k ∈ layers (2*m), 0 < ang k → ∀ i, |(ratio z k i).arg| ≤ (ang k:ℝ)/100) :
    (if b then V z 1 1 else deficit z) ≤ target := by
  have hs : 0 ≤ ((2*m:ℕ):ℝ)/2 * ∑ k ∈ layers (2*m), w.real.layerTerm z M b k :=
    mul_nonneg (by positivity) (sum_nonneg fun k hk =>
      (hc.scalar k hk).layer hi hk (capRadius_bound hf hi hu hk)
        (fun j => capHeight_bound (hc.angles k hk) fun h => ha k hk h j))
  have hx : w.real.boxes = [] := by simp [DualInput.real, hc.empty]
  have hw := hc.legal.real
  have h₀ := deficit_nonneg hf
  have he : Even (2*m) := even_two_mul m
  have h₁ := apply_layers hn he ho hi hf hw hμ hc.prices hs
  have h₂ := signed_bound (by omega) hg hc.matrix
  have h₃ := radial_sum (by omega) he hf h₀ hd hw
  have h₅ := mul_le_mul_of_nonneg_left (mean_le h₀ hd) hw.mean
  have h₆ := mul_le_mul_of_nonneg_left (reflected (by omega) ho hf hg) hw.proj
  obtain ⟨hp,hq,ht⟩ := hc.total
  have h₇ := mul_nonneg hp (div_nonneg h₀ zero_le_two)
  have h₈ := mul_nonneg hq (constant_nonneg z)
  have htarget : (if b then V z 1 1 else deficit z) =
      (if b then V z 1 1 else 0) + (if b then 0 else 2) * (deficit z / 2) := by
    cases b <;> simp
    ring
  apply le_trans _ ht
  rw [htarget, Dual.total]
  unfold d at h₇
  unfold zeta at h₈
  rw [mul_div_assoc w.real.mean D₀] at h₇
  simp only [sCoef, vCoef, hx, List.map_nil, List.sum_nil, zero_mul, sub_zero, add_zero] at h₂ h₇ ⊢
  linarith only [h₁,h₂,h₃,h₅,h₆,h₇,h₈]

end Erdos1045.Cone.Low

