module

public import Diameter.FourierSpan
public import Diameter.ProjectionKernel

/-!
# Weighted real kernels from orthogonal complex columns

Each nonzero column contributes its rank-one orthogonal projection, weighted
by the specified nonnegative multiplier. Zero columns are allowed.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace Erdos1045.Spectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def mass (v : κ → ι → ℂ) (k : κ) : ℝ := ∑ i, ‖v k i‖ ^ 2

omit [Fintype κ] in
theorem mass_nonneg (v : κ → ι → ℂ) (k : κ) : 0 ≤ mass v k :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

def pairing (v : κ → ι → ℂ) (x : ι → ℝ) (k : κ) : ℂ := ∑ i, v k i * (x i : ℂ)

def kernel (v : κ → ι → ℂ) (a : κ → ℝ) (i j : ι) : ℝ :=
  (∑ k, ((a k / mass v k : ℝ) : ℂ) * conj (v k j) * v k i).re

theorem pairing_sum (v : κ → ι → ℂ) (x : ι → ℝ) (c : κ → ℂ) :
    (∑ i, x i * (∑ k, c k * v k i).re) = ∑ k, (c k * pairing v x k).re := by
  simp only [pairing, mul_sum, Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, Complex.mul_re (c k * v k i), Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem kernel_symm (v : κ → ι → ℂ) (a : κ → ℝ) (i j : ι) :
    kernel v a i j = kernel v a j i := by
  simp only [kernel, Complex.re_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem kernel_act (v : κ → ι → ℂ) (a : κ → ℝ) (x : ι → ℝ) (i : ι) :
    Projection.act (kernel v a) x i =
      (∑ k, ((a k / mass v k : ℝ) : ℂ) * conj (pairing v x k) * v k i).re := by
  simp only [Projection.act, kernel, pairing, map_sum, map_mul, Complex.conj_ofReal,
    Complex.re_sum, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [show ((a k / mass v k : ℝ) : ℂ) * (conj (v k j) * (x j : ℂ)) * v k i =
    ((a k / mass v k : ℝ) : ℂ) * conj (v k j) * v k i * (x j : ℂ) by ring]
  rw [Complex.mul_re _ (x j : ℂ), Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero]

theorem kernel_form (v : κ → ι → ℂ) (a : κ → ℝ) (x : ι → ℝ) :
    Projection.form (kernel v a) x x =
      ∑ k, a k * (‖pairing v x k‖ ^ 2 / mass v k) := by
  simp only [Projection.form, kernel_act]
  rw [pairing_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, mul_comm (conj _), Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

private theorem norm_coeff_mass (z : ℂ) (m : ℝ) (hm : 0 ≤ m) :
    ‖conj z / (m : ℂ)‖ ^ 2 * m = ‖z‖ ^ 2 / m := by
  rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hm]
  rcases hm.eq_or_lt with h | h
  · simp [← h]
  field_simp

theorem OrthogonalOn.bessel {v : κ → ι → ℂ} (hv : OrthogonalOn univ v)
    (x : ι → ℝ) : ∑ k, ‖pairing v x k‖ ^ 2 / mass v k ≤ ∑ i, x i ^ 2 := by
  let c (k : κ) := conj (pairing v x k) / (mass v k : ℂ)
  let y (i : ι) := ∑ k, c k * v k i
  have hy : ∑ i, ‖y i‖ ^ 2 = ∑ k, ‖pairing v x k‖ ^ 2 / mass v k := by
    unfold y
    rw [hv.sum_sq]
    exact sum_congr rfl fun k _ ↦ norm_coeff_mass (pairing v x k) _ (mass_nonneg v k)
  have hxy : ∑ i, x i * (y i).re = ∑ k, ‖pairing v x k‖ ^ 2 / mass v k := by
    unfold y
    rw [pairing_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    unfold c
    rw [div_mul_eq_mul_div, mul_comm (conj _), Complex.mul_conj', Complex.div_ofReal_re,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have h : (∑ i, 2 * (x i * (y i).re)) ≤ ∑ i, (x i ^ 2 + ‖y i‖ ^ 2) := by
    refine sum_le_sum fun i _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [sq_nonneg (x i - (y i).re), sq_nonneg (y i).im]
  rw [← mul_sum, sum_add_distrib, hy, hxy] at h
  linarith only [h]

theorem OrthogonalOn.row {v : κ → ι → ℂ} (hv : OrthogonalOn univ v)
    (a : κ → ℝ) (i : ι) :
    ∑ j, kernel v a i j ^ 2 ≤ ∑ k, a k ^ 2 * (‖v k i‖ ^ 2 / mass v k) := by
  let c (k : κ) := ((a k / mass v k : ℝ) : ℂ) * conj (v k i)
  calc
    _ ≤ ∑ j, ‖∑ k, c k * v k j‖ ^ 2 := by
      refine sum_le_sum fun j _ ↦ ?_
      rw [kernel_symm, kernel]
      exact sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))
    _ = _ := by
      rw [hv.sum_sq]
      refine sum_congr rfl fun k _ ↦ ?_
      change ‖c k‖ ^ 2 * mass v k = _
      unfold c
      rw [Complex.ofReal_div, div_mul_eq_mul_div, mul_div_assoc, norm_mul, mul_pow, mul_assoc,
        norm_coeff_mass _ _ (mass_nonneg v k), Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- A diagonal bound for each observed mode gives the squared row norm bound
needed in the weighted projection estimate. -/
theorem OrthogonalOn.kernelBounds {v : κ → ι → ℂ} (hv : OrthogonalOn univ v)
    {a d : κ → ℝ} {B : ℝ} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, a k ≤ B)
    (hB : 0 ≤ B) (hd : ∀ k, a k ≠ 0 → 0 ≤ d k)
    (he : ∀ k, a k ≠ 0 → ∀ i, ‖v k i‖ ^ 2 ≤ d k * mass v k) :
    Projection.KernelBounds (kernel v a) B (∑ k, a k ^ 2 * d k) where
  symm := kernel_symm v a
  pos x := by
    rw [kernel_form]
    exact sum_nonneg fun k _ ↦ mul_nonneg (ha k)
      (div_nonneg (sq_nonneg _) (mass_nonneg v k))
  top x := by
    rw [kernel_form]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hv.bessel x) hB)
    rw [mul_sum]
    exact sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hb k)
      (div_nonneg (sq_nonneg _) (mass_nonneg v k))
  row i := by
    apply (hv.row a i).trans
    refine sum_le_sum fun k _ ↦ ?_
    by_cases h : a k = 0
    · simp [h]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rcases (mass_nonneg v k).eq_or_lt with hm | hm
    · rw [← hm, div_zero]
      exact hd k h
    exact (div_le_iff₀ hm).mpr (he k h i)

theorem OrthogonalOn.form_sum {v : κ → ι → ℂ} (hv : OrthogonalOn univ v)
    (a : κ → ℝ) (x : ι → ℝ) (hx : ∀ i, (x i : ℂ) = ∑ k, v k i) :
    Projection.form (kernel v a) x x = ∑ k, a k * mass v k := by
  have h (k : κ) : pairing v x k = (mass v k : ℂ) := by
    have h₁ := hv.coefficient (fun _ ↦ 1) (mem_univ k)
    simp only [one_mul, map_one, ← hx, Complex.conj_ofReal] at h₁
    exact h₁
  rw [kernel_form]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [h, Complex.norm_of_nonneg (mass_nonneg v k)]
  by_cases hm : mass v k = 0
  · simp [hm]
  field_simp

end Erdos1045.Spectral
