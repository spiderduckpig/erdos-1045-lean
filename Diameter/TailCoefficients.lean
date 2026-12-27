module

public import Diameter.Defs
public import Diameter.FourierBounds
import Diameter.BuildAfterTailFrame

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n l : ℕ} {K : ℝ}

theorem b_product (hl : 2 ≤ l) (hu : l + 2 ≤ n) :
    b n (l + 1) * b n (n - l + 1) = g n l ^ 2 *
      (1 + 2 * n / (((l : ℝ) - 1) * (n - (l : ℝ) - 1))) := by
  let _ : NeZero n := ⟨by omega⟩
  have hp := u_pos (by omega : 0 < l + 1) (by omega : l + 1 < n)
  have hq := u_pos (by omega : 0 < l - 1) (by omega : l - 1 < n)
  have ha : 0 < (l : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < l by omega))
  have hb : (l : ℝ) + 1 < n := by exact_mod_cast (show l + 1 < n by omega)
  have hc : 0 < (n : ℝ) - (l : ℝ) - 1 := by linarith only [hb]
  have hd : u n (n - l + 1) = u n (l - 1) := by
    rw [show n - l + 1 = n - (l - 1) by omega, u_reflect (by omega)]
  rw [b, b, hd, g, ite_eq_left ⟨hl, hu⟩, Nat.cast_add, Nat.cast_add,
    Nat.cast_one, Nat.cast_sub (by omega : l ≤ n)]
  field_simp
  ring

theorem b_pair_upper (hl : 3 ≤ l) (hu : l + 3 ≤ n)
    (hK : 1 ≤ K) (hk : (n : ℝ) ≤ (K - 1) * (2 * (n - 4 : ℝ))) :
    b n (l + 1) + b n (n - l + 1) ≤ 2 * K * g n l := by
  let _ : NeZero n := ⟨by omega⟩
  have h₁ := g_le_b (by omega : 2 ≤ l) (by omega : l + 2 ≤ n)
  have h₂ := g_le_b (by omega : 2 ≤ n - l) (by omega : n - l + 2 ≤ n)
  rw [g_reflect (by omega : l ≤ n)] at h₂
  have h₃ := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  have hp := g_pos (by omega : 2 ≤ l) (by omega : l + 2 ≤ n)
  have h₄ : 3 ≤ (l : ℝ) := by exact_mod_cast hl
  have h₅ : (l : ℝ) + 3 ≤ n := by exact_mod_cast hu
  have h₆ : 2 * ((n : ℝ)-4) ≤ ((l : ℝ)-1) * (n-(l : ℝ)-1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₄) (sub_nonneg.mpr h₅)]
  have h₇ : 0 < ((l : ℝ) - 1) * (n - (l : ℝ) - 1) :=
    mul_pos (by linarith only [h₄]) (by linarith only [h₅])
  have h₈ : 1 + 2 * n / (((l : ℝ) - 1) * (n - (l : ℝ) - 1)) ≤ 2 * K - 1 := by
    rw [← le_sub_iff_add_le', div_le_iff₀ h₇]
    linarith only [hk, mul_le_mul_of_nonneg_left h₆ (sub_nonneg.mpr hK)]
  have h₉ := mul_le_mul_of_nonneg_left h₈ (sq_nonneg (g n l))
  rw [← b_product (by omega : 2 ≤ l) (by omega)] at h₉
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₃, h₉]

theorem b_pair_128 (hn : 128 ≤ n) (hl : 3 ≤ l) (hu : l + 3 ≤ n) :
    b n (l + 1) + b n (n - l + 1) ≤ 2 * 1.52 * g n l := by
  have h : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  exact b_pair_upper hl hu (by norm_num) (by linarith)

theorem b_pair_10000 (hn : 10000 ≤ n) (hl : 3 ≤ l) (hu : l + 3 ≤ n) :
    b n (l + 1) + b n (n - l + 1) ≤ 2 * 1.501 * g n l := by
  have h : 10000 ≤ (n : ℝ) := by exact_mod_cast hn
  exact b_pair_upper hl hu (by norm_num) (by linarith)

end Erdos1045.Tail
