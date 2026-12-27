module

public import Diameter.Defs
public import Diameter.BoxMonotone
public import Diameter.TailScale
import Diameter.BuildAfterFiltersPeak

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n l m : ℕ}

theorem sine_lower_128 (hn : 128 ≤ n) : 3.14 ≤ (n : ℝ) * sine n 1 := by
  have h₁ : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₀ : 0 < (n : ℝ) := by positivity
  have h₂ : 0 ≤ π / n := by positivity
  have h₃ : π / n ≤ 0.025 := by
    rw [div_le_iff₀ h₀]
    linarith only [h₁, Real.pi_lt_d4]
  have h₄ := (sq_le_sq₀ h₂ (by norm_num : (0 : ℝ) ≤ 0.025)).mpr h₃
  have h₅ : 0.9998 * (π / n) ≤ Real.sin (π / n) := by
    nlinarith only [Real.sin_ge_sub_cube h₂, h₂, mul_le_mul_of_nonneg_left h₄ h₂]
  rw [← mul_div_assoc, div_le_iff₀ h₀] at h₅
  rw [sine, Nat.cast_one, mul_one, mul_comm]
  exact (show 3.14 ≤ 0.9998 * π by linarith only [Real.pi_gt_d4]).trans h₅

theorem g_midpoint_lower (hn : 128 ≤ n) (hm : n = 2 * m) :
    40 / 17 ≤ (n : ℝ) * g n m := by
  have hh : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
  have h₀ : 0 < (n : ℝ) := by positivity
  have h₁ : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs := sine_pos (n := n) (j := 1) (by omega) (by omega)
  have ha := sine_pos (n := n) (j := m + 1) (by omega) (by omega)
  have hb := sine_pos (n := n) (j := m - 1) (by omega) (by omega)
  have hx : 1.54 ≤ ((m : ℝ) - 1) * sine n 1 := by
    have h : 63 / 128 * (n : ℝ) ≤ (m : ℝ) - 1 := by linarith only [h₁, hh]
    linarith only [sine_lower_128 hn, mul_le_mul_of_nonneg_right h hs.le]
  have hy : sine n (m + 1) * sine n (m - 1) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul (show sine n (m + 1) ≤ 1 from Real.sin_le_one _)
      (show sine n (m - 1) ≤ 1 from Real.sin_le_one _) hb.le zero_le_one
  have hm' : (n : ℝ) - (m : ℝ) - 1 = m - (1 : ℝ) := by linarith only [hh]
  rw [g, ite_eq_left (show 2 ≤ m ∧ m + 2 ≤ n by omega), hm', u, u]
  field_simp
  nlinarith only [hy, (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1.54)
    ((show (0 : ℝ) ≤ 1.54 by norm_num).trans hx)).mpr hx]

theorem g_lower_128 (hn : 128 ≤ n) (he : Even n) (hl : 2 ≤ l) (hu : l + 2 ≤ n) :
    40 / 17 ≤ (n : ℝ) * g n l := by
  obtain ⟨m, hm⟩ := he
  have hm' : n = 2 * m := by omega
  refine (g_midpoint_lower hn hm').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  by_cases h : l ≤ m
  · exact Box.g_middle hl h (by omega)
  let _ : NeZero n := ⟨by omega⟩
  rw [← g_reflect (show l ≤ n by omega)]
  exact Box.g_middle (by omega) (by omega) (by omega)

end Erdos1045.Tail
