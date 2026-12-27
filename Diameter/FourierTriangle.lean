module

public import Diameter.FourierAngular

/-!
# Triangle inequalities for the real, imaginary and full angular fields
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Finset Real

private theorem triangle_finite {ι : Type*} [Fintype ι] (f g h : ι → ℝ)
    (hfg : ∀ i, |h i| ≤ |f i| + |g i|) :
    √((∑ i, h i ^ 2)/2) ≤ √((∑ i, f i ^ 2)/2) + √((∑ i, g i ^ 2)/2) := by
  have ht := sum_le_sum (s := univ) fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hfg i) 2
  simp only [add_sq, sq_abs, sum_add_distrib, mul_assoc, ← Finset.mul_sum] at ht
  have hu := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i ↦ |f i|) (fun i ↦ |g i|)
  simp only [sq_abs] at hu
  rw [sqrt_div (by positivity : 0 ≤ ∑ i, h i ^ 2), sqrt_div (by positivity : 0 ≤ ∑ i, f i ^ 2),
    sqrt_div (by positivity : 0 ≤ ∑ i, g i ^ 2), ← add_div]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  apply (sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [add_sq, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  linarith only [ht,hu]

theorem triangle_array {ι κ : Type*} [Fintype ι] [Fintype κ] (f g h : ι → κ → ℝ)
    (hfg : ∀ i j, |h i j| ≤ |f i j| + |g i j|) :
    √((∑ i, ∑ j, h i j ^ 2)/2) ≤
      √((∑ i, ∑ j, f i j ^ 2)/2) + √((∑ i, ∑ j, g i j ^ 2)/2) := by
  simpa only [Fintype.sum_prod_type] using triangle_finite
    (fun p : ι × κ ↦ f p.1 p.2) (fun p ↦ g p.1 p.2) (fun p ↦ h p.1 p.2)
    (fun p ↦ hfg p.1 p.2)

variable {n : ℕ} [NeZero n]

theorem angular_real (θ : ZMod n → ℝ) :
    √(realEnergy (tangent (turn θ))) ≤
      √(realEnergy (angleField θ)) + √(imagEnergy (tangent (loss θ))) := by
  apply triangle_array (fun a i ↦ (chord (angleField θ) a i).re)
    (fun a i ↦ (chord (tangent (loss θ)) a i).im)
    (fun a i ↦ (chord (tangent (turn θ)) a i).re)
  intro a i
  have he : (chord (tangent (turn θ)) a i).re =
      (chord (angleField θ) a i).re + (chord (tangent (loss θ)) a i).im := by
    rw [chord_angle_decompose, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, one_mul]
    ring
  rw [he]
  exact abs_add_le _ _

theorem angular_imag (θ : ZMod n → ℝ) :
    √(imagEnergy (angleField θ)) ≤
      √(imagEnergy (tangent (turn θ))) + √(realEnergy (tangent (loss θ))) := by
  apply triangle_array (fun a i ↦ (chord (tangent (turn θ)) a i).im)
    (fun a i ↦ (chord (tangent (loss θ)) a i).re)
    (fun a i ↦ (chord (angleField θ) a i).im)
  intro a i
  rw [chord_angle_decompose, Complex.add_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_add]
  exact abs_add_le _ _

theorem angular_energy (θ : ZMod n → ℝ) :
    √(energy (angleField θ)) ≤
      √(energy (tangent (turn θ))) + √(energy (tangent (loss θ))) := by
  apply triangle_array (fun a i ↦ ‖chord (tangent (turn θ)) a i‖)
    (fun a i ↦ ‖chord (tangent (loss θ)) a i‖)
    (fun a i ↦ ‖chord (angleField θ) a i‖)
  intro a i
  simp only [abs_norm, chord_angle_decompose]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_I, one_mul]

end Erdos1045.Spectral
