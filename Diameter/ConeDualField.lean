module

public import Diameter.ConeDualLegal
public import Diameter.ConeLayers
public import Diameter.ConePrefix
public import Diameter.FourierOpposite
import Diameter.BuildGroup0353

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.Dual

open Real Finset Perimeter

variable {n k : ℕ} [NeZero n] {z : Fin n → ℂ} {D₀ μ : ℝ}

/-- Contribution of the constant mode to the real-part energy. -/
def constantCost (z : Fin n → ℂ) : ℝ := deficit z ^ 2 / (2 * (n:ℝ)^2)

omit [NeZero n] in
theorem constant_nonneg (z : Fin n → ℂ) : 0 ≤ constantCost z :=
  div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (sq_nonneg _))

omit [NeZero n] in
theorem mean_le (h₀ : 0 ≤ deficit z) (hd : deficit z ≤ D₀) :
    constantCost z ≤ D₀ / (n:ℝ)^2 * (deficit z / 2) := by
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd h₀)
    (show 0 ≤ 2 * (n:ℝ)^2 by positivity)
  rw [← sq] at h
  refine le_trans h ?_
  exact le_of_eq (by ring)

theorem edge_le (hn : 2 ≤ n) (ho : BoundaryOrder z) (hf : Feasible z) :
    (n:ℝ)/2 * angular z 1 - deficit z / 2 ≤
      (n:ℝ)^2 * ((cos (π / (2 * n)))⁻¹ - 1) / 2 := by
  have he := edge_eq hn z
  unfold edgeAngle at he
  have ht := OddCase.sideRadius_le hn ho hf
  linarith only [he, mul_le_mul_of_nonneg_left ht (sq_nonneg (n:ℝ))]

theorem log_le (hn : 2 ≤ n) (hi : Function.Injective z) (hμ : μ ≤ logRatio z) :
    (n:ℝ)/2 * (∑ k ∈ layers n, mass n k * (V z 1 k - angular z k)) +
      ((n:ℝ)-1) / n * (deficit z / 2) ≤ -μ/2 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he (k : ℕ) :
      (n:ℝ)/2 * (mass n k * (V z 1 k - angular z k)) =
        weight n k * V z 1 k - weight n k * angular z k := by
    rw [mass]
    field_simp
  rw [Finset.mul_sum]
  simp only [he, sum_sub_distrib]
  have ht := log_identity hn hi
  unfold totalEntropy angularTotal at ht
  linarith only [ht, hμ]

theorem far_le (hn : 4 ≤ n) (he : Even n) (hf : Feasible z) :
    (n:ℝ)/2 * (realPart z (n/2) + imagPart z (n/2) - angular z (n/2)) ≤
      deficit z / 2 := by
  let k := n/2
  have hk : k ∈ layers n := mem_layers.mpr ⟨by unfold k; omega, le_rfl⟩
  have ha : sin (angle n k) = 1 := by
    have hd := regularDiameter_even (NeZero.pos n) he
    change 2 * sin (angle n k) = 2 at hd
    linarith
  have hr (i : Fin n) : ‖ratio z k i‖ ≤ 1 := by
    have h := OddCase.X_mul_sin_le hf (le_refl 1) hk i
    rwa [← norm_ratio z hk, ha, mul_one] at h
  have hp (i : Fin n) :
      ((ratio z k i).re - 1)^2 + (ratio z k i).im^2 - (‖ratio z k i‖ - (ratio z k i).re) ≤
        1 - (ratio z k i).re := by
    have heq := Complex.sq_norm (ratio z k i)
    rw [Complex.normSq_apply] at heq
    linarith only [heq, mul_le_mul_of_nonneg_left (hr i) (norm_nonneg (ratio z k i))]
  have hs := sum_le_sum (s := univ) (fun i _ => hp i)
  change (n:ℝ)/2 * (realPart z k + imagPart z k - angular z k) ≤ _
  unfold realPart imagPart angular
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← Complex.re_sum, mean_ratio z hk, deficit_eq]
  exact le_of_eq (by ring)

theorem radial_le (hn : 4 ≤ n) (he : Even n) (hf : Feasible z) (h₀ : 0 ≤ deficit z)
    (hd : deficit z ≤ D₀) (hk : k ∈ layers n) :
    Spectral.rowX z k (n/2) ≤ (2*D₀ / (n:ℝ)^2) * (deficit z / 2) := by
  refine (Spectral.opposite_real hn he hf hk).trans ?_
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd h₀) (sq_nonneg (n:ℝ))
  rw [← sq] at h
  exact h.trans (le_of_eq (by ring))

variable {m : ℕ} [NeZero m] {x : Fin (2*m) → ℂ}

theorem reflection_le (hm : 8 ≤ m) (ho : BoundaryOrder x)
    (hf : Feasible x) (hg : Word.Gauge x) :
    Spectral.cov x 2 1 (-1) / 2 + 0.81 * constantCost x ≤ 1.62 * (deficit x / 2) := by
  have h := reflected_bound (by omega) hf ho
  rw [Spectral.cov_two (by omega)]
  unfold constantCost
  have he := deficit_correction hg
  change ‖Spectral.hat (OddCase.cyclic x) (-1)‖ ^ 2 ≤
    0.81 * (1 - ‖Spectral.hat (OddCase.cyclic x) 1‖ ^ 2) at h
  linarith only [he, mul_le_mul_of_nonneg_left h (sq_nonneg ((2*m:ℕ):ℝ))]

end Erdos1045.Cone.Dual
