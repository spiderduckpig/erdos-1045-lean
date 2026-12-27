module

public import Diameter.Defs
public import Diameter.TailConcentration
import Diameter.BuildGroup0305

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

namespace Concentration

open Box.Green

variable {n l : ℕ} {v u e : ℝ}

def invN (n : ℕ) : ℝ := 1 / (n : ℝ)

def price (v : ℝ) (l : ℕ) (e : ℝ) := 1 / ((l : ℝ) + 1) - v + e * v ^ 2

theorem tiny (hn : 128 ≤ n) : invN n ≤ 1 / 128 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)

theorem tiny_sq (hv : 0 ≤ v) (hv' : v ≤ 1 / 128) : v ^ 2 ≤ 1 / 16384 :=
  (pow_le_pow_left₀ hv hv' 2).trans (by norm_num)

theorem invN_nonneg (n : ℕ) : 0 ≤ invN n := by unfold invN; positivity

theorem pi_sq : π ^ 2 ≤ 9.87 :=
  (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2).trans (by norm_num)

theorem sin_angle_pos (hl : 0 < l) (hn : l < n) : 0 < Real.sin (Box.angle n l) := by
  have hn₀ : 0 < n := by omega
  rw [Box.angle, mul_comm]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
    rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ))]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hn) Real.pi_pos)

theorem sinc_pos (hl : 0 < l) (hn : l < n) : 0 < sinc n l := by
  have hn₀ : 0 < n := by omega
  exact div_pos (sin_angle_pos hl hn) (by unfold Box.angle; positivity)

theorem sinc_le (hl : 0 < l) (hn : l < n) : sinc n l ≤ 1 := by
  have hn₀ : 0 < n := by omega
  have hp : 0 < Box.angle n l := by unfold Box.angle; positivity
  rw [sinc, div_le_one hp]
  exact Real.sin_le hp.le

theorem sinc_lower (hl : 0 < l) (hn : l < n) :
    1 - (1.645 * (l : ℝ)^2) * invN n ^ 2 ≤ sinc n l := by
  have hn₀ : 0 < n := by omega
  have hp : 0 < Box.angle n l := by unfold Box.angle; positivity
  have h : Box.angle n l ^ 2 ≤ 9.87 * (l : ℝ)^2 * invN n ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pi_sq
      (sq_nonneg (l : ℝ))) (sq_nonneg (invN n)))
    unfold Box.angle invN
    exact le_of_eq (by ring)
  rw [sinc, le_div_iff₀ hp]
  linarith only [Real.sin_ge_sub_cube hp.le, mul_le_mul_of_nonneg_right h hp.le]

theorem sinc_pair (hl : 2 ≤ l) (hn : l + 2 ≤ n) :
    1 - 3.29 * ((l : ℝ)^2 + 1) * invN n ^ 2 ≤ sinc n (l-1) * sinc n (l+1) := by
  have h₁ := sinc_lower (by omega : 0 < l - 1) (by omega : l - 1 < n)
  have h₂ := sinc_lower (by omega : 0 < l + 1) (by omega : l + 1 < n)
  rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one] at h₁
  rw [Nat.cast_add, Nat.cast_one] at h₂
  have hp := sub_nonneg.mpr (sinc_le (by omega : 0 < l - 1) (by omega : l - 1 < n))
  have hq := sub_nonneg.mpr (sinc_le (by omega : 0 < l + 1) (by omega : l + 1 < n))
  linarith only [h₁, h₂, mul_nonneg hp hq]

theorem gamma_sinc (ha : Box.active n l) :
    Box.gamma n l * (sinc n (l-1) * sinc n (l+1)) =
      (1 / ((l : ℝ) + 1) - invN n) * sinc n 1 ^ 2 := by
  obtain ⟨ho, hl, hu⟩ := ha
  have hp := sin_angle_pos (by omega : 0 < l - 1) (by omega : l - 1 < n)
  have hq := sin_angle_pos (by omega : 0 < l + 1) (by omega : l + 1 < n)
  have hc : 0 < (l : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < l by omega))
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Box.gamma, ite_eq_left ⟨ho,hl,hu⟩, sinc, sinc, sinc, invN]
  unfold Box.angle at hp hq ⊢
  rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one] at hp
  rw [Nat.cast_add, Nat.cast_one] at hq
  rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_add, Nat.cast_one, one_mul]
  generalize Real.sin (((l : ℝ) - 1) * π / n) = s at hp ⊢
  generalize Real.sin (((l : ℝ) + 1) * π / n) = t at hq ⊢
  field_simp
  ring

theorem price_upper (hn : 128 ≤ n) (ha : Box.active n l) (he : 0 ≤ e)
    (hnum : 3.29 * ((l : ℝ)^2 + 1) / ((l : ℝ) + 1) ≤
      e * (1 - 3.29 * ((l : ℝ)^2 + 1) / 16384)) :
    Box.gamma n l ≤ price (invN n) l e := by
  have hl := ha.2.1
  have hu := ha.2.2
  have hp := sinc_pos (by omega : 0 < l - 1) (by omega : l - 1 < n)
  have hq := sinc_pos (by omega : 0 < l + 1) (by omega : l + 1 < n)
  have h₀ : 0 ≤ 1 / ((l : ℝ) + 1) - invN n := by
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (show l + 1 ≤ n by omega)))
  let U := 3.29 * ((l : ℝ)^2 + 1)
  have hv := invN_nonneg n
  have hs := tiny_sq hv (tiny hn)
  have h₁ : 0 ≤ U := by unfold U; positivity
  have h₂ : 0 ≤ price (invN n) l e := add_nonneg h₀ (by positivity)
  have h₃ : (1 / ((l : ℝ) + 1) - invN n) * U ≤ e * (1 - U * invN n ^ 2) := by
    change U / ((l : ℝ) + 1) ≤ e * (1 - U / 16384) at hnum
    rw [div_eq_mul_inv] at hnum
    rw [div_eq_mul_inv]
    linarith only [hnum, mul_nonneg hv h₁, mul_le_mul_of_nonneg_left hs (mul_nonneg he h₁)]
  apply le_of_mul_le_mul_right _ (mul_pos hp hq)
  rw [gamma_sinc ha]
  have h₄ : sinc n 1 ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (sinc_pos (by decide) (by omega : 1 < n)).le
      (sinc_le (by decide) (by omega)) 2
  refine (mul_le_mul_of_nonneg_left h₄ h₀).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sinc_pair (n := n) (l := l) (by omega) (by omega)) h₂)
  unfold price
  unfold U at h₃
  linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg (invN n))]

end Concentration

end Erdos1045.Tail
