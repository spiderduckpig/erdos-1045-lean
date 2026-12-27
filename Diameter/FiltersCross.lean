module

public import Diameter.FourierAngular
import Diameter.BuildAfterConvexSmallTest

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Finset Real Spectral

variable {n : ℕ} [NeZero n]

theorem tangent_cross_pair (t r : ZMod n → ℝ) (a i : ZMod n) :
    (chord (tangent t) a i).re * (chord (tangent r) a i).im +
    (chord (tangent t) a i).im * (chord (tangent r) a i).re =
      (chord (tangent (fun j => t j * r j)) a i).re := by
  by_cases ha : a = 0
  · simp [ha]
  have hd : w (i+a) - w i ≠ 0 := by
    intro e
    exact ha (add_left_cancel (show i+a = i+0 by
      rw [add_zero, w_injective (sub_eq_zero.mp e)]))
  have he : chord (tangent t) a i * (((r (i+a)+r i)/2 : ℝ) : ℂ) +
      (((t (i+a)+t i)/2 : ℝ) : ℂ) * chord (tangent r) a i =
      chord (tangent (fun j => t j * r j)) a i +
      Complex.I * (((t (i+a)*r i + t i*r (i+a))/2 : ℝ) : ℂ) := by
    simp only [chord, tangent]
    push_cast
    field_simp
    ring
  have he' := congrArg Complex.re he
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero] at he'
  rw [(chord_tangent r ha i).1, (chord_tangent t ha i).1]
  exact he'

theorem tangent_cross (t r : ZMod n → ℝ) (a : ZMod n) :
    (∑ i, (chord (tangent t) a i).re * (chord (tangent r) a i).im) +
    (∑ i, (chord (tangent t) a i).im * (chord (tangent r) a i).re) = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  rw [← sum_add_distrib]
  simp only [tangent_cross_pair, ← Complex.re_sum, Spectral.chord_sum _ ha]
  rw [Complex.re_sum]
  apply sum_eq_zero
  intro i _
  rw [tangent, mul_right_comm, mul_div_cancel_right₀ _ (w_ne_zero i)]
  simp [Complex.mul_re]

def mixedAngle (t r : ZMod n → ℝ) :=
  ∑ a, ∑ i, (chord (tangent t) a i).re * (chord (tangent r) a i).im

theorem mixedAngle_le (t r : ZMod n → ℝ) {T U : ℝ}
    (ht : realEnergy (tangent t) ≤ T^2) (hr : imagEnergy (tangent r) ≤ U^2)
    (hT : 0 ≤ T) (hU : 0 ≤ U) :
    |mixedAngle t r| ≤ 2*T*U := by
  have he := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod n × ZMod n))
    (fun p => (chord (tangent t) p.1 p.2).re)
    (fun p => (chord (tangent r) p.1 p.2).im)
  simp only [Fintype.sum_prod_type] at he
  unfold realEnergy at ht
  unfold imagEnergy at hr
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine he.trans ?_
  rw [show (2*T*U)^2 = 2*T^2 * (2*U^2) by ring]
  exact mul_le_mul (by linarith only [ht]) (by linarith only [hr]) (by positivity) (by positivity)

theorem angle_energies (θ : ZMod n → ℝ) :
    realEnergy (angleField θ) =
        realEnergy (tangent (turn θ)) + imagEnergy (tangent (Spectral.loss θ)) -
          mixedAngle (turn θ) (Spectral.loss θ) ∧
    imagEnergy (angleField θ) =
        imagEnergy (tangent (turn θ)) + realEnergy (tangent (Spectral.loss θ)) -
          mixedAngle (turn θ) (Spectral.loss θ) := by
  have hc := sum_congr (s₂ := univ) rfl fun a _ =>
    tangent_cross (turn θ) (Spectral.loss θ) a
  rw [sum_add_distrib, sum_const_zero] at hc
  constructor
  · simp only [realEnergy, imagEnergy, mixedAngle, chord_angle_decompose,
      Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, ← sub_eq_add_neg, sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
    ring
  · simp only [realEnergy, imagEnergy, mixedAngle, chord_angle_decompose,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_add, add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
    linarith only [hc]

end Erdos1045.Filters
