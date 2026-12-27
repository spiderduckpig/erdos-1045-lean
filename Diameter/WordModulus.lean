module

public import Diameter.WordCosine

/-!
# Contraction of the angular quadratic form under absolute value

A finite Fourier expansion turns the sign inequality for the kernel
into a pointwise comparison of the off-diagonal terms.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word.Sine

open Finset Spectral Tail
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]

def powerSum (f : ZMod n → ℝ) : ℝ :=
  ∑ k, weight k * ‖hat (realList f) k‖ ^ 2

theorem powerSum_nonneg (f : ZMod n → ℝ) : 0 ≤ powerSum f :=
  sum_nonneg fun k _ => mul_nonneg (weight_nonneg k) (sq_nonneg _)

theorem power_eq (f : ZMod n → ℝ) (k : ZMod n) :
    (n : ℝ) ^ 2 * ‖hat (realList f) k‖ ^ 2 =
      ∑ i, ∑ j, f i * f j * (w ((j - i) * k)).re := by
  let g (i : ZMod n) := w (-(i * k)) * realList f i
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he : (n : ℝ) * ‖hat (realList f) k‖ = ‖∑ i, g i‖ := by
    rw [hat_apply, norm_mul, norm_inv, Complex.norm_natCast, mul_inv_cancel_left₀ hn]
  rw [← mul_pow, he]
  have hsq (x : ℂ) : ‖x‖ ^ 2 = (x * conj x).re := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hsq, map_sum, sum_mul, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  have hp : g i * conj (g j) = ((f i * f j : ℝ) : ℂ) * w ((j - i) * k) := by
    unfold g
    rw [map_mul, realList, realList, Complex.conj_ofReal, conj_w, neg_neg,
      sub_mul, sub_eq_add_neg, w_add, Complex.ofReal_mul]
    ring
  rw [hp, Complex.re_ofReal_mul]

theorem powerSum_eq (f : ZMod n → ℝ) :
    (n : ℝ) ^ 2 * powerSum f =
      ∑ i, ∑ j, f i * f j * kernel (j - i) := by
  rw [powerSum, mul_sum]
  have step (k : ZMod n) :
      (n : ℝ) ^ 2 * (weight k * ‖hat (realList f) k‖ ^ 2) =
      ∑ i, ∑ j, f i * f j * (weight k * (w ((j - i) * k)).re) := by
    rw [mul_left_comm, power_eq, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp_rw [step]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

theorem abs_powerSum_le (hn : 2 ≤ n) (g : ZMod n → ℝ) :
    powerSum (fun i => |g i|) ≤ powerSum g := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n : ℝ) ^ 2)
  rw [powerSum_eq, powerSum_eq]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : j = i
  · rw [h, ← sq, sq_abs, sq]
  · rw [← abs_mul]
    exact mul_le_mul_of_nonpos_right (le_abs_self _)
      (kernel_nonpos hn (sub_ne_zero.mpr h))

theorem center_powerSum (g : ZMod n → ℝ) :
    powerSum (fluctuation g) = powerSum (fun i => |g i|) := by
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · rw [hk, weight_zero, zero_mul, zero_mul]
  have he : realList (fluctuation g) =
      (fun i => realList (fun j => |g j|) i -
        (((n : ℝ)⁻¹ * ∑ j, |g j| : ℝ) : ℂ)) := by
    funext i
    rw [realList, fluctuation, Complex.ofReal_sub, realList]
  have h0 (c : ℂ) : hat (fun _ => c) k = 0 := by
    rw [hat_apply, ← sum_mul]
    simp only [← mul_neg, sum_w_mul, ite_eq_right (neg_ne_zero.mpr hk), zero_mul, mul_zero]
  rw [he, hat_sub, h0, sub_zero]

theorem modulus_contraction (hn : 2 ≤ n) (g : ZMod n → ℝ) :
    powerSum (fluctuation g) ≤ powerSum g := by
  rw [center_powerSum]
  exact abs_powerSum_le hn g

end Erdos1045.Word.Sine
