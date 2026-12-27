module

public import Diameter.Defs
public import Diameter.TailSplit
import Diameter.BuildAfterTailAngularFilter

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n] {C X v : ZMod n → ℂ}

def rephase (θ : Fin n → ℝ) (i : Fin n) := θ i - mean θ

def spin (t : ℝ) := Complex.exp (-(t : ℂ) * Complex.I)

def rotated (θ : Fin n → ℝ) (C : ZMod n → ℂ) (i : ZMod n) :=
  spin (mean θ) * C i

theorem spin_re (t : ℝ) : (spin t).re = Real.cos t := by
  rw [spin, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

theorem spin_im (t : ℝ) : (spin t).im = -Real.sin t := by
  rw [spin, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

theorem norm_spin (t : ℝ) : ‖spin t‖ = 1 := by
  rw [spin, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

theorem spin_phase (t x : ℝ) :
    spin t * Complex.exp ((x : ℂ) * Complex.I) =
      Complex.exp (((x - t : ℝ) : ℂ) * Complex.I) := by
  rw [spin, ← Complex.exp_add, Complex.ofReal_sub, sub_mul]
  congr 1
  ring

theorem mean_rephase (θ : Fin n → ℝ) : mean (rephase θ) = 0 := by
  unfold rephase
  rw [mean_sub, mean_const, sub_self]

omit [NeZero n] in
theorem rephase_period (θ : Fin n → ℝ) (t : Fin n) (h : ∀ i, θ (i+t) = θ i) (i : Fin n) :
    rephase θ (i+t) = rephase θ i := by
  rw [rephase, rephase, h]

theorem rephase_energy (θ : Fin n → ℝ) :
    energy (realList (grid (rephase θ))) = energy (realList (grid θ)) := by
  simp only [energy, chord, realList, grid, rephase, Complex.ofReal_sub,
    sub_sub_sub_cancel_right]

omit [NeZero n] in
theorem rotated_period (θ : Fin n → ℝ) (hC : ∀ i, C (i + m) = C i) (i : ZMod n) :
    rotated θ C (i + m) = rotated θ C i := by rw [rotated, rotated, hC]

theorem rotated_chord (θ : Fin n → ℝ) (C : ZMod n → ℂ) (a i : ZMod n) :
    chord (rotated θ C) a i = spin (mean θ) * chord C a i := by
  rw [chord, chord, rotated, rotated, ← mul_sub, mul_div_assoc]

theorem rotated_real (θ : Fin n → ℝ) (C : ZMod n → ℂ) :
    edgeReal (rotated θ C) =
      fun i => Real.cos (mean θ) * edgeReal C i + Real.sin (mean θ) * edgeImag C i := by
  funext i
  rw [edgeReal, rotated_chord, Complex.mul_re, spin_re, spin_im, edgeReal, edgeImag]
  ring

theorem rotated_radial (θ : Fin n → ℝ) (C : ZMod n → ℂ) (i : Fin n) :
    radial (rotated θ C) i = Real.cos (mean θ) * radial C i +
      Real.sin (mean θ) * transverse C i := by
  rw [radial, edgeImag, rotated_chord, Complex.mul_im, spin_re, spin_im, radial, edgeImag,
    transverse, edgeReal]
  ring

theorem norm_linear_square (a b : ℝ) (ha : |a| ≤ 1) (x y : ℂ) :
    ‖(a : ℂ) * x + (b : ℂ) * y‖ ^ 2 ≤ 1.25 * ‖x‖ ^ 2 + 5 * b ^ 2 * ‖y‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h := mul_le_mul_of_nonneg_right ha (norm_nonneg x)
  rw [one_mul] at h
  refine (pow_le_pow_left₀ (by positivity) (add_le_add_left h (|b| * ‖y‖)) 2).trans ?_
  have he : (|b| * ‖y‖) ^ 2 = b ^ 2 * ‖y‖ ^ 2 := by rw [mul_pow, sq_abs]
  linarith only [sq_nonneg (‖x‖ / 2 - 2 * (|b| * ‖y‖)), he]

theorem V_linear_square (a b : ℝ) (ha : |a| ≤ 1) (p q : ZMod n → ℝ) :
    V (fun i => a * p i + b * q i) ≤ 1.25 * V p + 5 * b ^ 2 * V q := by
  unfold V
  simp only [Complex.ofReal_add, Complex.ofReal_mul, hat_add, hat_const_mul]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun l _ => ?_
  refine (mul_le_mul_of_nonneg_left (norm_linear_square a b ha _ _) (g_nonneg n l.val)).trans_eq ?_
  ring

theorem rotated_energy (θ : Fin n → ℝ) (hs : Split C X v m) :
    V (edgeReal (rotated θ C)) ≤
      1.25 * V (edgeReal v) + 5 * Real.sin (mean θ) ^ 2 * V (edgeImag C) := by
  rw [rotated_real, ← hs.V_total]
  exact V_linear_square _ _ (Real.abs_cos_le_one _) _ _

end Erdos1045.Tail
