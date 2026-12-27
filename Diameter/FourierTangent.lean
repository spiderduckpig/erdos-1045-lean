module

public import Diameter.FourierSpectrum
import Diameter.BuildAfterFourierWeighted

/-!
# Energy of a tangent displacement

The imaginary part of a tangent chord is the mean of the endpoint angles.
Its signed correction to the total energy is a product of the endpoint
angles. Both statements hold before summation and without a mean condition.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Finset

private theorem unit_pair {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hd : p ≠ q)
    (x y : ℝ) :
    ((p * x - q * y) / (p - q)).re = (x+y)/2 ∧
    ‖(p * x - q * y) / (p - q)‖^2 = ‖((x : ℂ) - y)/(p-q)‖^2 + x*y := by
  have hp' : p.re * p.re + p.im * p.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hp, one_pow]
  have hq' : q.re * q.re + q.im * q.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hq, one_pow]
  have hpos := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hd)).ne'
  constructor
  · rw [Complex.div_re, ← add_div, div_eq_div_iff hpos (two_ne_zero : (2:ℝ) ≠ 0)]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (x-y) * hp' + (y-x) * hq'
  · rw [norm_div, norm_div, div_pow, div_pow, add_comm _ (x*y), sub_eq_iff_eq_add.symm, ← sub_div,
      Complex.sq_norm (p-q), div_eq_iff hpos]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (x*(x-y)) * hp' + (y*(y-x)) * hq'

variable {n : ℕ} [NeZero n]

/-- Tangent displacement at each vertex, for real angular velocities. -/
def tangent (θ : ZMod n → ℝ) (i : ZMod n) : ℂ := Complex.I * w i * θ i

theorem chord_tangent (θ : ZMod n → ℝ) {a : ZMod n} (ha : a ≠ 0) (i : ZMod n) :
    (chord (tangent θ) a i).im = (θ (i+a)+θ i)/2 ∧
    ‖chord (tangent θ) a i‖^2 =
      ‖chord (fun j ↦ (θ j : ℂ)) a i‖^2 + θ (i+a)*θ i := by
  have hd : w (i+a) ≠ w i :=
    fun h ↦ ha (add_left_cancel (show i+a = i+0 from (w_injective h).trans (add_zero i).symm))
  have hh := unit_pair (norm_w _) (norm_w _) hd (θ (i+a)) (θ i)
  have ht : chord (tangent θ) a i =
      Complex.I * ((w (i+a) * θ (i+a) - w i * θ i) / (w (i+a) - w i)) := by
    rw [chord, tangent, tangent, ← mul_div_assoc, mul_sub, ← mul_assoc, ← mul_assoc]
  rw [ht, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    norm_mul, Complex.norm_I, one_mul]
  exact hh

theorem offdiag_product (θ : ZMod n → ℝ) :
    ∑ a ∈ univ.erase (0 : ZMod n), ∑ i, θ (i+a) * θ i =
      (∑ i, θ i)^2 - ∑ i, (θ i)^2 := by
  rw [sum_erase_eq_sub (mem_univ _), sum_comm, sq, Finset.mul_sum]
  simp only [← Finset.sum_mul, add_zero, sq]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  exact congrArg (fun x : ℝ ↦ x * θ i) (Equiv.sum_comp (Equiv.addLeft i) θ)

theorem tangent_energy (θ : ZMod n → ℝ) :
    energy (tangent θ) = energy (fun i ↦ (θ i : ℂ)) +
      ((∑ i, θ i)^2 - ∑ i, (θ i)^2)/2 := by
  unfold energy
  rw [← offdiag_product, ← add_div]
  congr 1
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod n)),
    ← sum_erase_add _ (fun a ↦ ∑ i, ‖chord (fun j ↦ (θ j : ℂ)) a i‖^2)
      (mem_univ (0 : ZMod n))]
  simp only [chord_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero, add_zero]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ (chord_tangent θ (mem_erase.mp ha).1 i).2

theorem tangent_imag (θ : ZMod n → ℝ) :
    imagEnergy (tangent θ) =
      (((n : ℝ)-2) * (∑ i, (θ i)^2) + (∑ i, θ i)^2)/4 := by
  have he (a : ZMod n) (ha : a ∈ univ.erase (0 : ZMod n)) :
      (∑ i, (chord (tangent θ) a i).im^2) =
        ((∑ i, (θ i)^2) + (∑ i, θ (i+a) * θ i))/2 := by
    have hv : ∑ i, θ (i+a)^2 = ∑ i, (θ i)^2 :=
      Equiv.sum_comp (Equiv.addRight a) (fun i ↦ (θ i)^2)
    have ht := sum_congr (s₂ := univ) rfl fun i _ ↦
      show (chord (tangent θ) a i).im^2 =
        (θ (i+a)^2 + (θ i)^2 + 2 * (θ (i+a) * θ i))/4 by
          rw [(chord_tangent θ (mem_erase.mp ha).1 i).1]
          ring
    rw [ht, ← sum_div, sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, hv]
    ring
  rw [imagEnergy, ← sum_erase_add _ _ (mem_univ (0 : ZMod n)), sum_congr rfl he]
  simp only [chord_zero, Complex.zero_im, zero_pow (by decide : 2 ≠ 0), sum_const_zero, add_zero,
    ← sum_div, sum_add_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ,
    ZMod.card, nsmul_eq_mul, Nat.cast_sub (NeZero.one_le), Nat.cast_one, offdiag_product]
  ring

theorem tangent_real (θ : ZMod n → ℝ) :
    realEnergy (tangent θ) = energy (fun i ↦ (θ i : ℂ)) -
      ((n : ℝ) * (∑ i, (θ i)^2) - (∑ i, θ i)^2)/4 := by
  have h := real_add_imag_energy (tangent θ)
  rw [tangent_imag, tangent_energy] at h
  linarith

theorem sum_square_le (θ : ZMod n → ℝ) :
    (∑ i, θ i)^2 ≤ (n : ℝ) * ∑ i, (θ i)^2 := by
  simpa only [one_mul, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1:ℝ)) θ

theorem tangent_real_le (θ : ZMod n → ℝ) :
    realEnergy (tangent θ) ≤ energy (fun i ↦ (θ i : ℂ)) := by
  rw [tangent_real]
  linarith only [sum_square_le θ]

theorem tangent_imag_le (θ : ZMod n → ℝ) :
    imagEnergy (tangent θ) ≤ (n : ℝ)/2 * ∑ i, (θ i)^2 := by
  rw [tangent_imag]
  linarith only [sum_square_le θ, show 0 ≤ ∑ i, (θ i)^2 by positivity]

end Erdos1045.Spectral
