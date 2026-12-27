module

public import Diameter.Defs
public import Diameter.TailKernel

/-!
# Uniform spectral constants from order 128

The third harmonic is isolated. The elementary rational majorant then
suffices at every other active frequency.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

open Spectral
open scoped Real

variable {n l : ℕ}

theorem gamma_three (hn : 128 ≤ n) : Box.gamma n 3 ≤ 0.251 := by
  have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  let a := π / n
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 0.025 := by
    unfold a
    rw [div_le_iff₀ hn₀]
    linarith only [Real.pi_lt_d4, hn']
  have hc : 0.9995 ≤ Real.cos a := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x := a),
      pow_le_pow_left₀ ha.le ha' 2]
  have hd : 0.9986 ≤ Real.cos (2 * a) := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x := 2 * a),
      pow_le_pow_left₀ ha.le ha' 2]
  have hs : Real.sin a ≠ 0 := by
    simpa [a, sine] using (sine_pos (n := n) (j := 1) (by decide) (by omega)).ne'
  have u₂ : u n 2 = 2 * Real.cos a := by
    unfold u sine
    rw [Nat.cast_one, mul_one, Nat.cast_ofNat,
      show π * 2 / n = 2 * a by unfold a; ring, Real.sin_two_mul]
    change _ / Real.sin a = _
    field_simp
  have u₄ : u n 4 = 4 * Real.cos a * Real.cos (2 * a) := by
    unfold u sine
    rw [Nat.cast_one, mul_one, Nat.cast_ofNat,
      show π * 4 / n = 2 * (2 * a) by unfold a; ring, Real.sin_two_mul,
      Real.sin_two_mul]
    change _ / Real.sin a = _
    field_simp
    ring
  rw [gamma_active (by unfold Box.active; exact ⟨by decide, by decide, by omega⟩),
    g, ite_eq_left (by constructor <;> omega)]
  norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat]
  rw [u₂, u₄]
  have hc₀ : 0 < Real.cos a := by linarith
  have hd₀ : 0 < Real.cos (2 * a) := by linarith
  rw [div_le_iff₀ (by positivity)]
  have hp := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.9995) hc 2)
    hd (by norm_num) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hp hn₀.le, hn₀]

theorem gamma_other (hn : 128 ≤ n) (he : Even n) (ha : Box.active n l)
    (h₃ : l ≠ 3) (h₃' : n - l ≠ 3) : Box.gamma n l ≤ 0.173 := by
  obtain ⟨ho, h₁, h₂⟩ := ha
  rw [Nat.odd_iff] at ho
  have hl : (5 : ℝ) ≤ l := by exact_mod_cast (show 5 ≤ l by omega)
  have hk : (l : ℝ) + 5 ≤ n := by
    have hk' : l + 5 ≤ n := by obtain ⟨m, rfl⟩ := he; omega
    exact_mod_cast hk'
  have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) - l + 1 := by linarith
  refine (gamma_upper ⟨Nat.odd_iff.mpr ho, h₁, h₂⟩).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hk), hn']

theorem adjacent_product (hl : 2 ≤ l) (hn : l + 2 ≤ n) :
    u n (l + 1) * u n (l - 1) = u n l ^ 2 - 1 := by
  have hs := (sine_pos (n := n) (j := 1) (by decide) (by omega)).ne'
  have hp : 2 * sine n (l + 1) * sine n (l - 1) =
      (1 - 2 * sine n 1 ^ 2) - (1 - 2 * sine n l ^ 2) := by
    unfold sine
    rw [Real.two_mul_sin_mul_sin, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ l),
      Nat.cast_one, mul_one,
      show π * ((l : ℝ) + 1) / n - π * ((l : ℝ) - 1) / n =
        2 * (π / n) by ring,
      show π * ((l : ℝ) + 1) / n + π * ((l : ℝ) - 1) / n =
        2 * (π * l / n) by ring, Real.cos_two_mul_eq_one_sub,
      Real.cos_two_mul_eq_one_sub]
  unfold u
  field_simp
  linarith only [hp]

theorem frequency_cancellation (hn6 : 6 ≤ n) (hl : 2 ≤ l) (hn : l + 2 ≤ n) :
    (l : ℝ) * (n - (l : ℝ)) ≤ (n - 1 : ℝ) * u n l ^ 2 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hy : (l : ℝ) + 2 ≤ n := by exact_mod_cast hn
  have hmin : 2 * (n - 2 : ℝ) ≤ (l : ℝ) * (n - (l : ℝ)) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have hN' : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  have hbound : (n : ℝ) ^ 2 ≤ (n - 1 : ℝ) * ((l : ℝ) * (n - (l : ℝ))) := by
    linarith only [mul_le_mul_of_nonneg_left hmin (by linarith : 0 ≤ (n - 1 : ℝ)),
      sq_nonneg ((n : ℝ) - 6), hN']
  have hprod : 0 ≤ (l : ℝ) * (n - (l : ℝ)) :=
    mul_nonneg (by positivity) (by linarith)
  have hu := (div_le_iff₀ hN).mp (u_lower (by omega : 0 < l) (by omega : l < n))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hN)
  linarith only [mul_le_mul_of_nonneg_left hbound hprod,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hprod hu 2)
      (by linarith : 0 ≤ (n - 1 : ℝ))]

theorem gamma_u_squared (ha : Box.active n l) :
    Box.gamma n l * u n l ^ 2 ≤ (l : ℝ) * (n - (l : ℝ)) / n := by
  have hl := ha.2.1
  have hn := ha.2.2
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h₁ := u_pos (by omega : 0 < l + 1) (by omega : l + 1 < n)
  have h₂ := u_pos (by omega : 0 < l - 1) (by omega : l - 1 < n)
  have hc := frequency_cancellation (by omega : 6 ≤ n) (by omega : 2 ≤ l) (by omega)
  rw [gamma_active ha, g, ite_eq_left (by constructor <;> omega),
    div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hN,
    mul_assoc (n : ℝ) (u n (l + 1)), adjacent_product (by omega) (by omega)]
  linarith only [mul_le_mul_of_nonneg_left hc hN.le]

theorem gamma_sine (n l : ℕ) :
    (n : ℝ) * sine n l * Box.gamma n l ≤ π := by
  by_cases ha : Box.active n l
  · have hl := ha.2.1
    have hn := ha.2.2
    have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h₁ := sine_pos (n := n) (j := 1) (by decide) (by omega)
    have h₂ := u_pos (by omega : 0 < l) (by omega : l < n)
    have hy := (gamma_u_squared ha).trans (u_lower (by omega) (by omega))
    have hz : Box.gamma n l * u n l ≤ 1 := by
      apply le_of_mul_le_mul_right _ h₂
      linarith only [hy]
    have hw : Box.gamma n l * sine n l ≤ sine n 1 := by
      rw [u, ← mul_div_assoc, div_le_one h₁] at hz
      exact hz
    have hs : sine n 1 ≤ π / n := by
      simp only [sine, Nat.cast_one, mul_one]
      exact Real.sin_le (by positivity)
    linarith only [(le_div_iff₀ hN).mp (hw.trans hs)]
  rw [Box.gamma, ite_eq_right ha, mul_zero]
  exact Real.pi_pos.le

variable [NeZero n]

theorem gamma_bound (he : Even n) (hn : 128 ≤ n) (l : ℕ) :
    Box.gamma n l ≤ 0.251 := by
  by_cases ha : Box.active n l
  · by_cases hl : l = 3
    · rw [hl]; exact gamma_three hn
    by_cases hk : n - l = 3
    · rw [← gamma_reflect he (by have := ha.2.2; omega : l ≤ n), hk]
      exact gamma_three hn
    exact (gamma_other hn he ha hl hk).trans (by norm_num)
  rw [Box.gamma, ite_eq_right ha]
  norm_num

theorem sine_nonneg (k : ZMod n) : 0 ≤ sine n k.val := by
  by_cases h : k.val = 0
  · simp [sine, h]
  exact (sine_pos (Nat.pos_of_ne_zero h) k.val_lt).le

/-- Simultaneous price for the squared norm and squared first difference. -/
theorem gamma_joint (he : Even n) (hn : 128 ≤ n) (k : ZMod n) :
    6 * Box.gamma n k.val ^ 2 +
      ((n : ℝ) * sine n k.val * Box.gamma n k.val) ^ 2 / 24 ≤ 0.62 := by
  let l := k.val
  have hg₀ := Box.gamma_nonneg n l
  have hx : 0 ≤ (n : ℝ) * sine n l * Box.gamma n l :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sine_nonneg k)) hg₀
  by_cases ha : Box.active n l
  · by_cases ht : l = 3 ∨ n - l = 3
    · have hs : sine n l = sine n 3 := by
        rcases ht with h | h
        · rw [h]
        · rw [← sine_reflect k.val_lt.le, h]
      have hN : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      have hb : (n : ℝ) * sine n l ≤ 3 * 3.1416 := by
        rw [hs, sine, Nat.cast_ofNat]
        have ht := Real.sin_le (show 0 ≤ π * 3 / n by positivity)
        linarith only [(le_div_iff₀ hN).mp ht, Real.pi_lt_d4]
      have hu : (n : ℝ) * sine n l * Box.gamma n l ≤ 3 * 3.1416 * 0.251 :=
        mul_le_mul hb (gamma_bound he hn l) hg₀ (by norm_num)
      linarith only [pow_le_pow_left₀ hg₀ (gamma_bound he hn l) 2,
        pow_le_pow_left₀ hx hu 2]
    push Not at ht
    have hb := gamma_other hn he ha ht.1 ht.2
    linarith only [pow_le_pow_left₀ hg₀ hb 2,
      pow_le_pow_left₀ hx ((gamma_sine n l).trans Real.pi_lt_d4.le) 2]
  change ¬ Box.active n k.val at ha
  rw [Box.gamma, ite_eq_right ha]
  norm_num

end Erdos1045.Tail
