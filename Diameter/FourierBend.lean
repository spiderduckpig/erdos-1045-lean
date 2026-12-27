module

public import Diameter.FourierPoly
public import Diameter.FourierSpinSize
public import Diameter.TailCross

/-!
# Curvature of the angular quadratic part

The quadratic contribution of the tangent velocities exactly cancels the
zeroth-order contribution of the accelerations, up to the angular energy.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Finset Real
open Tail (ratios realList)
open Frozen (sizeSq)

variable {n : ℕ} [NeZero n]

theorem accel_component (θ η : ZMod n → ℝ) (i : ZMod n) :
    (accel θ η i / w i).re = -(cos (θ i) * η i ^ 2) := by
  have hh : accel θ η i / w i =
      -(Complex.exp ((θ i : ℂ) * Complex.I) * (η i : ℂ)^2) := by
    rw [div_eq_iff (w_ne_zero i), accel, velocity, tangent]
    linear_combination (w i * Complex.exp ((θ i : ℂ) * Complex.I) * (η i : ℂ)^2) *
      Complex.I_mul_I
  rw [hh, ← Complex.ofReal_pow, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]

theorem accel_sum (θ η : ZMod n → ℝ) :
    2 * (∑ p, (ratios (accel θ η) p).re) =
      -((n:ℝ)-1) * ∑ i, cos (θ i) * η i ^ 2 := by
  have hh (a : ZMod n) (ha : a ∈ univ.erase (0 : ZMod n)) :
      (∑ i, (chord (accel θ η) a i).re) = -(∑ i, cos (θ i) * η i ^ 2) := by
    rw [← Complex.re_sum, chord_sum _ (mem_erase.mp ha).1, Complex.re_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ accel_component θ η i
  rw [Tail.sum_ratios _ Complex.re Complex.zero_re,
    ← sum_erase_add _ _ (mem_univ (0 : ZMod n)), sum_congr rfl hh, sum_const,
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_sub NeZero.one_le, Nat.cast_one]
  simp only [chord_zero, Complex.zero_re, sum_const_zero, add_zero]
  ring

theorem tangent_cancel (η : ZMod n → ℝ) :
    -((n:ℝ)-1) * (∑ i, η i ^ 2) - 2 * (∑ p, (ratios (tangent η) p ^ 2).re) =
      -2 * energy (realList η) := by
  have hh := Tail.signed_ratios (tangent η)
  rw [sum_neg_distrib, tangent_imag, tangent_real] at hh
  unfold realList
  linarith only [hh]

namespace SpinBounds

variable {θ η : ZMod n → ℝ} {S u : ℝ}

theorem cos_change (h : SpinBounds θ S) (k : SpinBounds η u) (hs : S ≤ 0.0625)
    (hu : u ≤ 1) :
    2 * (∑ p, (ratios (accel θ η) p).re) ≤
      -((n:ℝ)-1) * (∑ i, η i ^ 2) + 0.001 := by
  have ht : (∑ i, (1 - cos (θ i)) * η i ^ 2) ≤ 0.0001 * ∑ i, η i ^ 2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hv := pow_le_pow_left₀ (abs_nonneg _) (h.angle_limit hs i) 2
    rw [sq_abs] at hv
    linarith only [hv, one_sub_sq_div_two_le_cos (x := θ i)]
  simp only [sub_mul, one_mul, sum_sub_distrib] at ht
  have hn : 0 ≤ (n:ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (NeZero.one_le : 1 ≤ n))
  rw [accel_sum]
  linarith only [mul_le_mul_of_nonneg_left ht hn, k.mass, pow_le_pow_left₀ k.nonneg hu 2,
    show 0 ≤ ∑ i, η i ^ 2 by positivity]

theorem bend (h : SpinBounds θ S) (k : SpinBounds η u) (hs : S ≤ 0.0625) (hu : u ≤ 1) :
    polyBend (ratios (angleField θ)) (ratios (velocity θ η)) (ratios (accel θ η)) ≤
      -2 * u^2 + 0.04 := by
  have hu₀ := k.nonneg
  have h₁ := bilinear_bound (by norm_num : (0:ℝ) ≤ 0.063) (by norm_num : (0:ℝ) ≤ 0.1)
    (h.angle_size hs) (h.accel_bound k hs hu)
  have h₂ := difference_squares (by positivity : 0 ≤ 0.005*u)
    (by positivity : 0 ≤ 1.005*u + u) (h.difference k hs)
    (sizeSq_sum (by positivity) hu₀ (h.speed k hs) k.tangent_bound)
  have h₃ := tangent_cancel η
  rw [k.energy_eq] at h₃
  unfold polyBend
  linarith only [h.cos_change k hs hu, (abs_le.mp h₁).1, (abs_le.mp h₂).1, h₃,
    pow_le_pow_left₀ hu₀ hu 2]

end SpinBounds

end Erdos1045.Spectral
