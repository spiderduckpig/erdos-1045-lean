module

public import Diameter.ConeEntropy
public import Diameter.ProjectionEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Finset

variable {ι : Type*} [Fintype ι]

/-- One-sided entropy deviation. Negative weights use only the square-root term. -/
theorem entropy_weight {x v M : ℝ} (hx : 0 < x) (hv : v ≤ M) (hm : 0 ≤ M) :
    v * (x - 1) ≤ √(2 * phi x) * |v| + M * phi x := by
  have hp := phi_nonneg hx
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h]
    have he : x ≤ 1 + phi x + √(2 * phi x) := Projection.le_one_add_phi_add_sqrt hx
    linarith only [mul_le_mul_of_nonneg_left he h, mul_le_mul_of_nonneg_right hv hp]
  · rw [abs_of_nonpos h]
    have he : 1 - x ≤ √(2 * phi x) := by
      rcases le_total x 1 with h' | h'
      · apply le_sqrt_of_sq_le
        nlinarith only [sq_deviation_le hx h']
      exact (sub_nonpos.mpr h').trans (sqrt_nonneg _)
    linarith only [mul_le_mul_of_nonpos_left he h, mul_nonneg hm hp]

theorem entropy_support {x v : ι → ℝ} {U M : ℝ} (hx : ∀ i, 0 < x i)
    (hu : ∑ i, phi (x i) ≤ U) (hv : ∀ i, v i ≤ M) (hm : 0 ≤ M) :
    ∑ i, v i * (x i - 1) ≤ √(2 * U * ∑ i, (v i)^2) + M * U := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i => √(2 * phi (x i))) (fun i => |v i|)
  have he (i : ι) : √(2 * phi (x i)) ^ 2 = 2 * phi (x i) :=
    sq_sqrt (mul_nonneg (by norm_num) (phi_nonneg (hx i)))
  simp only [he, sq_abs, ← mul_sum] at hcs
  have ht := sum_le_sum (s := univ) fun i _ => entropy_weight (hx i) (hv i) hm
  rw [sum_add_distrib, ← mul_sum] at ht
  refine ht.trans (add_le_add (le_sqrt_of_sq_le ?_) (mul_le_mul_of_nonneg_left hu hm))
  exact hcs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num)) (sum_nonneg fun _ _ => sq_nonneg _))

/-- Upper bound for the total of k edge lengths using their unscaled entropy. -/
theorem arc_length {x : ι → ℝ} {U : ℝ} (hx : ∀ i, 0 < x i)
    (hu : ∑ i, phi (x i) ≤ U) (s : Finset ι) :
    ∑ i ∈ s, x i ≤ (s.card : ℝ) + √(2 * U * s.card) + U := by
  classical
  let v := fun i => if i ∈ s then (1 : ℝ) else 0
  have hv (i : ι) : v i ≤ 1 := by unfold v; split <;> norm_num
  have he := entropy_support hx hu hv zero_le_one
  have hv' (i : ι) : (v i)^2 = if i ∈ s then (1 : ℝ) else 0 :=
    by unfold v; split <;> norm_num
  simp only [hv', v, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
    univ_inter, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at he
  linarith

def tangentPrice (α : ℝ) (f : ℂ) : ℝ := f.im + ‖f‖ ^ 2 / (2 * α)

/-- Tangent inequality for the angular error of one complex edge. -/
theorem tangent_price {α : ℝ} (hα : 0 < α) (f c : ℂ) :
    (f * c).im ≤ α * (‖c‖ - c.re) + ‖c‖ * tangentPrice α f := by
  let g := f + (α : ℂ) * Complex.I
  have hg : ‖g‖ ^ 2 = ‖f‖ ^ 2 + 2 * α * f.im + α ^ 2 := by
    simp only [g, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
    ring
  have h : ‖g‖ ≤ α + tangentPrice α f := by
    unfold tangentPrice
    rw [← add_assoc, ← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2 * α)]
    nlinarith only [hg, sq_nonneg (‖g‖ - α)]
  have hi := Complex.im_le_norm (g * c)
  rw [norm_mul] at hi
  have hz : (g * c).im = (f * c).im + α * c.re := by
    simp [g, add_mul]
  rw [hz] at hi
  linarith only [hi, mul_le_mul_of_nonneg_right h (norm_nonneg c)]

/-- The angular support inequality, valid with either centered or
uncentered projection coefficients. -/
theorem angular_support {f c : ι → ℂ} {v : ι → ℝ} {U α e M ℓ p : ℝ}
    (hα : 0 < α) (hc : ∀ i, 0 < ‖c i‖) (hu : ∑ i, phi ‖c i‖ ≤ U)
    (he : ∑ i, (‖c i‖ - (c i).re) ≤ e) (hℓ : ∑ i, ‖c i‖ = Fintype.card ι * ℓ)
    (hv : ∀ i, v i = tangentPrice α (f i) - p) (hv0 : ∑ i, v i = 0)
    (hM : ∀ i, v i ≤ M) (hm : 0 ≤ M) :
    ∑ i, (f i * c i).im ≤ α * e +
      ℓ * ((∑ i, (f i).im) + (∑ i, ‖f i‖ ^ 2) / (2 * α)) +
      √(2 * U * ∑ i, (v i)^2) + M * U := by
  have ht := sum_le_sum (s := univ) fun i _ => tangent_price hα (f i) (c i)
  rw [sum_add_distrib, ← mul_sum] at ht
  have hp : ∑ i, tangentPrice α (f i) = Fintype.card ι * p := by
    simp only [hv, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hv0
    exact sub_eq_zero.mp hv0
  have hvp : ∑ i, ‖c i‖ * tangentPrice α (f i) =
      (∑ i, v i * (‖c i‖ - 1)) + ℓ * ∑ i, tangentPrice α (f i) := by
    have had (i : ι) : ‖c i‖ * tangentPrice α (f i) =
        v i * (‖c i‖ - 1) + v i + p * ‖c i‖ := by rw [hv]; ring
    simp only [had, sum_add_distrib, ← mul_sum, hv0, hℓ, hp]
    ring
  rw [hvp] at ht
  have hp' : ∑ i, tangentPrice α (f i) =
      (∑ i, (f i).im) + (∑ i, ‖f i‖ ^ 2) / (2 * α) := by
    simp only [tangentPrice, sum_add_distrib, ← sum_div]
  rw [hp'] at ht
  linarith only [ht, mul_le_mul_of_nonneg_left he hα.le,
    entropy_support (x := fun i => ‖c i‖) hc hu hM hm]

theorem angle_of_sides {β b : ℝ} (hβ : |β| ≤ π) (hb : 0 ≤ b)
    (h₁ : sin (β - b) < 0) (h₂ : sin (-β - b) < 0) : |β| < b := by
  apply abs_lt.mpr
  have h := abs_le.mp hβ
  constructor
  · by_contra! he
    exact h₂.not_ge (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [h.1]))
  · by_contra! he
    exact h₁.not_ge (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [h.2]))

end Erdos1045.Cone
