module

public import Diameter.Defs
public import Diameter.TailPrices

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

namespace Concentration

open Box.Green

variable {n m l : ℕ} {v U Y R : ℝ}

theorem rho_lower (hm : 64 ≤ m) : 1 ≤ rho m := by
  rw [rho, le_div_iff₀ (by positivity : 0 < π / 2), one_mul]
  exact (amplitude_bounds_128 (by omega)).1

theorem tangent_ratio {x : ℝ} (hx : 0 < x) (hx' : x ≤ 0.013) :
    Real.tan x / x ≤ 1 + 0.35 * x ^ 2 := by
  have hc : 0.9999 ≤ Real.cos x := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x := x), pow_le_pow_left₀ hx.le hx' 2]
  have ht := (abs_le.mp (Real.sin_bound (show |x| ≤ 1 by
    rw [abs_of_pos hx]; linarith only [hx']))).2
  rw [abs_of_pos hx] at ht
  have ht' : Real.sin x ≤ x - 0.16 * x ^ 3 := by
    linarith only [ht, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hx' 2)
      (by positivity : 0 ≤ x ^ 3), (show 0 ≤ x ^ 3 by positivity)]
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hx, div_le_iff₀ (by linarith only [hc] : 0 < Real.cos x)]
  linarith only [ht', mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := x)) hx.le,
    mul_le_mul_of_nonneg_left hc (show 0 ≤ x ^ 3 by positivity),
    (show 0 ≤ x ^ 3 by positivity)]

theorem rho_upper (hm : 64 ≤ m) : rho m ≤ 1 + 0.88 * invN (2*m) ^ 2 := by
  let n := 2*m
  have hn : 128 ≤ n := by unfold n; omega
  have hn' : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by positivity
  let x := π / (2 * (n : ℝ))
  have h₀ : rho m = Real.tan x / x := by
    change (n : ℝ) * Real.tan x / (π / 2) = _
    unfold x
    field_simp
  have hx : x ≤ 0.013 := by
    unfold x
    rw [div_le_iff₀ (by positivity)]
    linarith only [hn', Real.pi_lt_d4]
  rw [h₀]
  refine (tangent_ratio (by unfold x; positivity) hx).trans ?_
  have he : x = π / 2 * invN n := by unfold x invN; ring
  rw [he, mul_pow]
  change _ ≤ 1 + 0.88 * invN n ^ 2
  linarith only [mul_le_mul_of_nonneg_right pi_sq (sq_nonneg (invN n)), sq_nonneg (invN n)]

theorem rho_square (hm : 64 ≤ m) : rho m ^ 2 ≤ 1 + 1.761 * invN (2*m) ^ 2 := by
  have hv := tiny_sq (invN_nonneg (2*m)) (tiny (by omega))
  have hp : 0 ≤ rho m := le_trans zero_le_one (rho_lower hm)
  linarith only [pow_le_pow_left₀ hp (rho_upper hm) 2,
    mul_le_mul_of_nonneg_left hv (sq_nonneg (invN (2*m))), sq_nonneg (invN (2*m))]

theorem amplitude_square (hm : 64 ≤ m) :
    Box.amplitude (2*m) ^ 2 / 2 ≤ 1.23371 + 2.25 * invN (2*m) ^ 2 := by
  have h₁ : π ^ 2 ≤ 9.86968 :=
    (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2).trans (by norm_num)
  have he : Box.amplitude (2*m) = rho m * (π / 2) := by
    rw [rho, div_mul_cancel₀ _ (by positivity : π / 2 ≠ 0)]
  rw [he, mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (rho m)), rho_square hm,
    sq_nonneg (invN (2*m))]

def cap (m l : ℕ) := rho m / sinc (2*m) l

theorem cap_square (hm : 64 ≤ m) (hl : 0 < l) (hu : l < 2*m) (hY : 0 ≤ Y)
    (hU : 0 ≤ 1 - 1.645 * (l : ℝ) ^ 2 / 16384)
    (hnum : 1.761 + 2 * 1.645 * (l : ℝ)^2 ≤
      Y * (1 - 1.645 * (l : ℝ)^2 / 16384) ^ 2) :
    cap m l ^ 2 ≤ 1 + Y * invN (2*m) ^ 2 := by
  have hs := sinc_lower hl hu
  have ht : 1 - 1.645 * (l : ℝ) ^ 2 / 16384 ≤ sinc (2*m) l := by
    have hv := tiny_sq (invN_nonneg (2*m)) (tiny (by omega))
    linarith only [hs, mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1.645 * (l : ℝ)^2)]
  have h₁ := hnum.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU ht 2) hY)
  rw [cap, div_pow, div_le_iff₀ (pow_pos (sinc_pos hl hu) 2)]
  linarith only [rho_square hm, hs, sq_nonneg (1 - sinc (2*m) l),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (invN (2*m)))]

end Concentration

end Erdos1045.Tail
