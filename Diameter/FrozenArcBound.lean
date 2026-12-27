module

public import Diameter.Defs
public import Diameter.FrozenAngle
public import Diameter.FrozenTurn
public import Diameter.ConeArc
public import Diameter.TailOmega
import Diameter.BuildAfterIntervalFourthInput

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Finset Real
open Tail (omegaField grid)
open scoped Fin.NatCast

theorem short_scale {n k : ℝ} (hn : 128 ≤ n) (hk : 0 ≤ k) (h : k ≤ 4) :
    3.125 * k ≤ n * sin (π * k / n) := by
  have hn₀ : 0 < n := by linarith
  let t := π * k / n
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 0.1 := (div_le_iff₀ hn₀).mpr (by
    linarith only [hn, h, mul_le_mul_of_nonneg_right pi_lt_d4.le hk])
  have hs : 0.998 * t ≤ sin t := by
    linarith only [sin_ge_sub_cube ht, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' 2) ht, ht]
  have he : n * t = π * k := mul_div_cancel₀ _ hn₀.ne'
  change _ ≤ n * sin t
  linarith only [he, mul_le_mul_of_nonneg_left hs hn₀.le, mul_le_mul_of_nonneg_right pi_gt_d4.le hk, hk]

theorem long_scale {n k : ℝ} (hn : 128 ≤ n) (hk : 0 ≤ k) (h : 2 * k ≤ n) :
    2 * k ≤ n * sin (π * k / n) := by
  have hn₀ : 0 < n := by linarith
  have ha : π * k / n ≤ π / 2 := (div_le_iff₀ hn₀).mpr (by
    linarith only [mul_le_mul_of_nonneg_left h pi_pos.le])
  have hb := Real.mul_le_sin (by positivity) ha
  apply le_trans _ (mul_le_mul_of_nonneg_left hb hn₀.le)
  exact le_of_eq (by field_simp)

variable {n k : ℕ} [NeZero n] {θ : Fin n → ℝ}

theorem arc_omega (θ : Fin n → ℝ) (i : Fin n) (hk : k ≤ n) :
    (∑ j ∈ Cone.arc i k, omegaField θ j) =
      (n : ℝ) * ((θ (i + (k : Fin n)) - θ i) / 2) := by
  have h := Cone.telescope (fun j => (θ j : ℂ)) i hk
  have he := congrArg Complex.re h
  simp only [Complex.re_sum, Cone.displacement, Complex.sub_re, Complex.ofReal_re,
    Nat.cast_one] at he
  unfold omegaField
  rw [← he, ← mul_sum]
  ring

theorem arc_square (θ : Fin n → ℝ) (i : Fin n) (hk : k ≤ n) :
    ((n : ℝ) * ((θ (i + (k : Fin n)) - θ i) / 2)) ^ 2 ≤ k * (8 * aS θ ^ 2) := by
  rw [← arc_omega θ i hk]
  have h₁ := sum_mul_sq_le_sq_mul_sq (Cone.arc i k) (fun _ => (1 : ℝ)) (omegaField θ)
  simp only [one_mul, one_pow, sum_const, Cone.arc_card i hk, nsmul_eq_mul, mul_one] at h₁
  have h₂ := sum_le_sum_of_subset_of_nonneg (f := fun j => omegaField θ j ^ 2)
    (subset_univ (Cone.arc i k)) (fun _ _ _ => sq_nonneg _)
  have h₃ := Tail.omega_mean θ (aS_sq θ).ge
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  rw [Tail.mean, ← div_eq_inv_mul, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn] at h₃
  exact h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans h₃) (by positivity))

theorem arc_angle (hn : 128 ≤ n) (θ : Fin n → ℝ) (i : Fin n) (_hk : 0 < k) (hk' : 2 * k ≤ n)
    (hΩ : ∀ j, |omegaField θ j| ≤ 2 * aS θ) :
    |(θ (i + (k : Fin n)) - θ i) / 2| ≤ 0.64 * aS θ * sin (π * k / n) := by
  have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hkn : 2 * (k : ℝ) ≤ n := by exact_mod_cast hk'
  have hn₀ : (0 : ℝ) < n := by linarith only [hn']
  have hS := aS₀ θ
  apply le_of_mul_le_mul_left _ hn₀
  by_cases hs : k ≤ 4
  · have h₁ := short_scale hn' (Nat.cast_nonneg k) (by exact_mod_cast hs)
    have h₂ : |∑ j ∈ Cone.arc i k, omegaField θ j| ≤ (k : ℝ) * (2 * aS θ) := by
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _ ∈ Cone.arc i k, 2 * aS θ := sum_le_sum (fun j _ => hΩ j)
        _ = _ := by rw [sum_const, nsmul_eq_mul, Cone.arc_card i (by omega)]
    rw [arc_omega θ i (by omega), abs_mul, abs_of_pos hn₀] at h₂
    linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hS]
  · have h₁ := long_scale hn' (Nat.cast_nonneg k) hkn
    have h₂ := arc_square θ i (show k ≤ n by omega)
    have h₃ : (5 : ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
    apply le_trans (b := 0.64 * aS θ * (2 * (k : ℝ)))
    · apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, sq_abs]
      linarith only [h₂, mul_le_mul_of_nonneg_right h₃
        (show 0 ≤ (k : ℝ) * aS θ ^ 2 by positivity),
        show 0 ≤ (k : ℝ) * aS θ ^ 2 by positivity]
    linarith only [mul_le_mul_of_nonneg_left h₁ hS]

end Erdos1045.Frozen
