module

public import Diameter.FourierSpectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Bounds on the multipliers of the chord field
-/

@[expose] public section

noncomputable section

open Finset
open scoped Real

namespace Erdos1045.Spectral

theorem pi_sq_le_ten : π ^ 2 ≤ 10 := by
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

theorem sin_parabolic_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) :
    x * (π - x) / π ≤ Real.sin x := by
  have half (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ π / 2) :
      y * (π - y) / π ≤ Real.sin y := by
    apply le_trans _ (Real.sin_ge_sub_cube hy)
    have h : y * π ≤ 6 := by nlinarith [pi_sq_le_ten, Real.pi_pos]
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg y)]
  rcases le_total x (π / 2) with h | h
  · exact half x hx h
  have he := half (π - x) (by linarith) (by linarith)
  rwa [Real.sin_pi_sub, sub_sub_cancel, mul_comm] at he

theorem u_lower {n k : ℕ} (hk : 0 < k) (hk' : k < n) :
    (k : ℝ) * (n - (k : ℝ)) / n ≤ u n k := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (hk.trans hk')
  have hkn : (k : ℝ) < n := by exact_mod_cast hk'
  have h1 : sine n 1 ≤ π / n := by
    simpa [sine] using Real.sin_le (by positivity : (0 : ℝ) ≤ π / n)
  rw [u, le_div_iff₀ (sine_pos (by decide) (by omega))]
  refine (mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr hkn.le)) hn.le)).trans ?_
  have hp := Real.pi_pos
  have hx : π * k / n ≤ π := by
    rw [div_le_iff₀ hn]
    exact mul_le_mul_of_nonneg_left hkn.le hp.le
  apply le_trans _ (sin_parabolic_lower (by positivity) hx)
  exact le_of_eq (by field_simp)

theorem u_slope {n i j : ℕ} (hi : 0 < i) (hij : i ≤ j) (hj : j < n) :
    (i : ℝ) * u n j ≤ (j : ℝ) * u n i := by
  have hj₀ : (0 : ℝ) < j := by exact_mod_cast hi.trans_le hij
  have hn : (0 : ℝ) < n := by exact_mod_cast (hi.trans_le hij).trans hj
  have hp := Real.pi_pos
  have hji : π * j / n ≤ π := by
    rw [div_le_iff₀ hn]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) hp.le
  have hc : (i : ℝ) / j ≤ 1 := by
    rw [div_le_one hj₀]
    exact_mod_cast hij
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    ⟨le_rfl, hp.le⟩ ⟨by positivity, hji⟩ (sub_nonneg.mpr hc) (by positivity : 0 ≤ (i : ℝ) / j)
      (sub_add_cancel _ _)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at h
  rw [show (i : ℝ) / j * (π * j / n) = π * i / n by field_simp] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hj₀, mul_comm (Real.sin (π * i / n)) (j : ℝ)] at h
  rw [u, u, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (sine_pos (by decide) (by omega)).le

theorem g_upper {n l : ℕ} (hl : 2 ≤ l) (hn : l + 2 ≤ n) :
    g n l ≤ n / (((l : ℝ) + 1) * (n - (l : ℝ) + 1)) := by
  have ha : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hb : (l : ℝ) + 1 < n := by exact_mod_cast (show l + 1 < n by omega)
  have hN : (0 : ℝ) < n := by linarith
  have h₁ := u_lower (by omega : 0 < l + 1) (by omega : l + 1 < n)
  have h₂ := u_lower (by omega : 0 < l - 1) (by omega : l - 1 < n)
  rw [Nat.cast_add, Nat.cast_one] at h₁
  rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one] at h₂
  have hp : 0 < ((l : ℝ) + 1) * (n - ((l : ℝ) + 1)) / n := by
    exact div_pos (mul_pos (by linarith) (by linarith)) hN
  have hq : 0 < ((l : ℝ) - 1) * (n - ((l : ℝ) - 1)) / n := by
    exact div_pos (mul_pos (by linarith) (by linarith)) hN
  rw [g, ite_eq_left ⟨hl, hn⟩]
  refine (div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith))
    (mul_pos (mul_pos hN hp) hq)
    (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hN.le) h₂ hq.le
      (mul_pos hN (hp.trans_le h₁)).le)).trans ?_
  have hl₁ : (l : ℝ) - 1 ≠ 0 := by linarith
  have hl₂ : (n : ℝ) - l - 1 ≠ 0 := by linarith
  rw [show (n : ℝ) - (l + 1 : ℝ) = n - (l : ℝ) - 1 by ring,
    show (n : ℝ) - (l - 1 : ℝ) = n - (l : ℝ) + 1 by ring]
  exact le_of_eq (by field_simp)

theorem g_le_b {n l : ℕ} (hl : 2 ≤ l) (hn : l + 2 ≤ n) :
    g n l ≤ b n (l + 1) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp := u_pos (by omega : 0 < l + 1) (by omega : l + 1 < n)
  have hq := u_pos (by omega : 0 < l - 1) (by omega : l - 1 < n)
  have hb : (l : ℝ) + 1 < n := by exact_mod_cast (show l + 1 < n by omega)
  have hs := u_slope (by omega : 0 < l - 1) (by omega : l - 1 ≤ l + 1)
    (by omega : l + 1 < n)
  rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_add, Nat.cast_one] at hs
  rw [g, ite_eq_left ⟨hl, hn⟩, b, Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hb.le)]

theorem b_upper {n l : ℕ} (hl : 2 ≤ l) (hn : l + 2 ≤ n) :
    b n (l + 1) ≤ g n l *
      (1 + 2 * n / (((l : ℝ) - 1) * (n - (l : ℝ) - 1))) := by
  let _ : NeZero n := ⟨by omega⟩
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp := u_pos (by omega : 0 < l + 1) (by omega : l + 1 < n)
  have hq := u_pos (by omega : 0 < l - 1) (by omega : l - 1 < n)
  have ha : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hb : (l : ℝ) + 1 < n := by exact_mod_cast (show l + 1 < n by omega)
  have h₁ : 0 < (l : ℝ) - 1 := by linarith
  have h₂ : 0 < (n : ℝ) - l - 1 := by linarith
  have hs := u_slope (by omega : 0 < n - (l + 1)) (by omega : n - (l + 1) ≤ n - (l - 1))
    (by omega : n - (l - 1) < n)
  rw [u_reflect (by omega : l - 1 ≤ n), u_reflect (by omega : l + 1 ≤ n),
    Nat.cast_sub (by omega : l + 1 ≤ n), Nat.cast_sub (by omega : l - 1 ≤ n),
    Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_add, Nat.cast_one] at hs
  rw [g, ite_eq_left ⟨hl, hn⟩, b, Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ l + 1)]

theorem b_two (n : ℕ) (hn : 6 ≤ n) : 2 * b n 2 ≤ 1 := by
  have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0 : ℝ) < n := by linarith
  have hs : sine n 1 ≠ 0 := (sine_pos (by decide) (by omega)).ne'
  have h2 : u n 2 = 2 * Real.cos (π / n) := by
    rw [u, div_eq_iff hs]
    simp only [sine, Nat.cast_one, Nat.cast_ofNat, mul_one]
    rw [show π * 2 / n = 2 * (π / n) by ring, Real.sin_two_mul]
    ring
  have hu := u_pos (by decide : 0 < 2) (by omega : 2 < n)
  have hx : Real.sin (π / n) ^ 2 ≤ 2 / n := by
    apply (Real.sin_sq_le_sq).trans
    field_simp
    linarith [pi_sq_le_ten]
  rw [le_div_iff₀ hN] at hx
  rw [b, Nat.cast_ofNat, ← mul_div_assoc, div_le_one (by positivity), h2]
  nlinarith only [hx, congrArg (fun x : ℝ ↦ x * n) (Real.sin_sq_add_cos_sq (π / n))]

end Erdos1045.Spectral
