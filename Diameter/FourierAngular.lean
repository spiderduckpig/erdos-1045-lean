module

public import Diameter.FourierTangent
public import Diameter.FourierBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Diameter.BuildAfterTailLog

/-!
# Angular displacements and chord energies
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Finset Real

variable {n : ℕ} [NeZero n]

def angleField (θ : ZMod n → ℝ) (i : ZMod n) : ℂ :=
  w i * Complex.exp ((θ i : ℂ) * Complex.I) - w i

def turn (θ : ZMod n → ℝ) (i : ZMod n) : ℝ := sin (θ i)
def loss (θ : ZMod n → ℝ) (i : ZMod n) : ℝ := 1 - cos (θ i)

theorem chord_sum (z : ZMod n → ℂ) {a : ZMod n} (ha : a ≠ 0) :
    ∑ i, chord z a i = ∑ i, z i / w i := by
  have hv := hat_div_w z 0
  rw [zero_add, ← hat_chord_zero z ha, hat_zero, hat_zero] at hv
  exact (mul_left_cancel₀ (inv_ne_zero (NeZero.ne (n : ℂ))) hv).symm

theorem angle_linear (θ : ZMod n → ℝ) :
    (∑ a, ∑ i, (chord (angleField θ) a i).re) =
      -((n : ℝ)-1) * ∑ i, (1 - cos (θ i)) := by
  have ht (a : ZMod n) (ha : a ∈ univ.erase (0 : ZMod n)) :
      (∑ i, (chord (angleField θ) a i).re) = -(∑ i, (1 - cos (θ i))) := by
    rw [← Complex.re_sum, chord_sum _ (mem_erase.mp ha).1, Complex.re_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [angleField, sub_div, mul_div_cancel_left₀ _ (w_ne_zero i), div_self (w_ne_zero i),
      Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, neg_sub]
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod n)), sum_congr rfl ht,
    sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_sub NeZero.one_le, Nat.cast_one]
  simp
  ring

theorem angle_decompose (θ : ZMod n → ℝ) (i : ZMod n) :
    angleField θ i = tangent (turn θ) i + Complex.I * tangent (loss θ) i := by
  have he : Complex.exp ((θ i : ℂ) * Complex.I) =
      (cos (θ i) : ℂ) + (sin (θ i) : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
  rw [angleField, tangent, tangent, turn, loss, he, Complex.ofReal_sub, Complex.ofReal_one,
    ← mul_assoc Complex.I, ← mul_assoc Complex.I, Complex.I_mul_I]
  ring

theorem chord_angle_decompose (θ : ZMod n → ℝ) (a i : ZMod n) :
    chord (angleField θ) a i =
      chord (tangent (turn θ)) a i + Complex.I * chord (tangent (loss θ)) a i := by
  unfold chord
  rw [angle_decompose, angle_decompose, ← mul_div_assoc, ← add_div]
  ring

private theorem lower_sine {x y τ : ℝ} (hx : |x| ≤ τ) (hy : |y| ≤ τ) (hτ : τ ≤ π)
    (hxy : y < x) : cos τ * (x-y) ≤ sin x - sin y := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope sin cos hxy continuous_sin.continuousOn
    (fun x _ ↦ hasDerivAt_sin x)
  have hct : |c| ≤ τ := abs_le.mpr ⟨(abs_le.mp hy).1.trans hc.1.le, hc.2.le.trans (abs_le.mp hx).2⟩
  have hv := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg c) hτ hct
  rw [cos_abs, he] at hv
  exact (le_div_iff₀ (sub_pos.mpr hxy)).mp hv

theorem turn_lower {x y τ : ℝ} (hx : |x| ≤ τ) (hy : |y| ≤ τ) (hτ : τ ≤ π) :
    cos τ * |x-y| ≤ |sin x - sin y| := by
  rcases lt_trichotomy y x with h|h|h
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact (lower_sine hx hy hτ h).trans (le_abs_self _)
  · simp [h]
  · rw [abs_sub_comm x y, abs_sub_comm (sin x) (sin y), abs_of_pos (sub_pos.mpr h)]
    exact (lower_sine hy hx hτ h).trans (le_abs_self _)

theorem loss_upper {x y τ : ℝ} (hx : |x| ≤ τ) (hy : |y| ≤ τ) :
    |(1-cos x) - (1-cos y)| ≤ τ * |x-y| := by
  have hu : |sin ((x+y)/2)| ≤ τ := by
    refine abs_sin_le_abs.trans ?_
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_add_le x y, hx, hy]
  have ht := mul_le_mul hu (abs_sin_le_abs (x := (x-y)/2))
    (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
  rw [show 1-cos x-(1-cos y) = -(cos x-cos y) by ring, abs_neg, cos_sub_cos, abs_mul,
    abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [ht]

theorem loss_point {x τ : ℝ} (hx : |x| ≤ τ) :
    (1-cos x)^2 ≤ τ^2/4*x^2 := by
  have hh : 1 - cos x ≤ x^2/2 := by linarith [one_sub_sq_div_two_le_cos (x := x)]
  have ht : x^2 ≤ τ^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr (cos_le_one _)) hh 2,
    mul_le_mul_of_nonneg_right ht (sq_nonneg x)]

theorem compare_energy (f g : ZMod n → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ i j, a * |f i - f j| ≤ b * |g i - g j|) :
    a^2 * energy (fun i ↦ (f i : ℂ)) ≤ b^2 * energy (fun i ↦ (g i : ℂ)) := by
  unfold energy
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ zero_le_two
  simp only [Finset.mul_sum]
  refine sum_le_sum fun u _ ↦ sum_le_sum fun i _ ↦ ?_
  simp only [chord, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    div_pow, ← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg ha (abs_nonneg _)) (h (i+u) i) 2) (sq_nonneg _)

end Erdos1045.Spectral
