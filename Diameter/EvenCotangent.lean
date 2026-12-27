module

public import Diameter.Defs
public import Diameter.EvenWronskian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Diameter.BuildGroup0297

/-!
# Bounding the Wronskian on the far intervals

The difference of adjacent cotangents dominates the square of the later
cosecant times the sine of the mesh. The resulting finite sum telescopes.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Finset Real Box Box.Green

variable {m j : ℕ}

private theorem quarter_lower : 0.7 ≤ cos (π / 4) := by
  rw [cos_pi_div_four]
  nlinarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg (2 : ℝ)]

private theorem cot_upper {x : ℝ} (hl : π / 4 ≤ x) (hu : x < π / 2) :
    cot x + x ≤ 1 + π / 4 := by
  have hs := sin_pos_of_pos_of_lt_pi (by linarith only [hl, pi_pos] : 0 < x)
    (by linarith only [hu, pi_pos])
  have hd : 0 ≤ x - π / 4 := sub_nonneg.mpr hl
  have h₁ : x - π / 4 ≤ 1 := by linarith only [hu, pi_lt_d2]
  have h₂ : 0.8 * (x - π / 4) ≤ sin (x - π / 4) := by
    refine le_trans ?_ (sin_ge_sub_cube hd)
    have h₃ : (x - π / 4) ^ 3 ≤ x - π / 4 := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hd (by nlinarith only [hd, h₁])
    linarith only [hd, h₃]
  have he : sin x - cos x = 2 * sin (x - π / 4) * cos (π / 4) := by
    rw [← sin_pi_div_two_sub x, sin_sub_sin, show (x - (π / 2 - x)) / 2 = x - π / 4 by ring,
      show (x + (π / 2 - x)) / 2 = π / 4 by ring]
  have hm := mul_le_mul h₂ quarter_lower (by norm_num) ((by positivity : 0 ≤ 0.8 * (x - π / 4)).trans h₂)
  rw [cot_eq_cos_div_sin, ← le_sub_iff_add_le, div_le_iff₀ hs]
  linarith only [he, hm, hd, mul_le_mul_of_nonneg_right (sin_le_one x) hd]

private theorem cot_lower {x : ℝ} (hl : 0 < x) (hu : x < π / 2) :
    π / 2 ≤ cot x + x := by
  have h := le_tan (sub_nonneg.mpr hu.le) (sub_lt_self _ hl)
  rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub, ← cot_eq_cos_div_sin] at h
  exact sub_le_iff_le_add.mp h

private theorem cot_cell {x d : ℝ} (hx : 0 < x) (hd : 0 < d) (hu : x + d < π / 2) :
    sin d * cot (x + d) ^ 2 + sin d ≤ cot x - cot (x + d) := by
  have h₁ := sin_pos_of_pos_of_lt_pi hx (by linarith only [hu, hd, pi_pos])
  have h₂ := sin_pos_of_pos_of_lt_pi (add_pos hx hd) (by linarith only [hu, pi_pos])
  have h₃ := sin_pos_of_pos_of_lt_pi hd (by linarith only [hu, hx, pi_pos])
  have hs : sin x ≤ sin (x + d) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hx, pi_pos]) hu.le (le_add_of_nonneg_right hd.le)
  calc
    _ = sin d / sin (x + d) ^ 2 := by
      rw [cot_eq_cos_div_sin]
      field_simp
      linarith only [sin_sq_add_cos_sq (x + d)]
    _ ≤ sin d / (sin x * sin (x + d)) :=
      div_le_div_of_nonneg_left h₃.le (by positivity) (by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hs h₂.le)
    _ = _ := by
      have h := sin_sub (x + d) x
      rw [add_sub_cancel_left] at h
      rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, h]
      field_simp

private theorem grid_sin_lower (hm : 15 ≤ m) : 0.99 * b m ≤ sin (b m) := by
  have hM : (15 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 ≤ b m := by unfold b; positivity
  have hu : b m ≤ 0.21 := by
    rw [b, div_le_iff₀ (by linarith)]
    linarith only [pi_lt_d2, hM]
  linarith only [sin_ge_sub_cube hl, hl, mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hl hu 2) hl]

theorem cot_sum_bound (hm : 15 ≤ m) (hl : π / 4 ≤ b m * j) (hu : j ≤ h m) :
    sin (b m) * (∑ s ∈ Ico j (h m), cot (b m * (s + 1 : ℕ)) ^ 2) ≤ 0.232 := by
  have hm₀ : 0 < m := by omega
  have h₀ : 0 < b m * j := by linarith only [hl, pi_pos]
  have he : ∀ s ∈ Ico j (h m), sin (b m) * cot (b m * (s + 1 : ℕ)) ^ 2 + sin (b m) ≤
      cot (b m * s) - cot (b m * (s + 1 : ℕ)) := by
    intro s hs
    obtain ⟨hs₀, hs₁⟩ := mem_Ico.mp hs
    have hd := before_quarter hm₀ (show s + 1 ≤ h m by omega)
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hd ⊢
    exact cot_cell (h₀.trans_le (grid_angle_le hs₀ m)) (by unfold b; positivity) hd
  have hh := sum_le_sum he
  rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hu,
    sum_sub_distrib] at hh
  have ht := sum_Ico_sub (fun s : ℕ => cot (b m * s)) hu
  rw [sum_sub_distrib] at ht
  have h₁ := cot_upper hl (before_quarter hm₀ hu)
  have h₂ := cot_lower (h₀.trans_le (grid_angle_le hu m)) (before_quarter hm₀ le_rfl)
  have h₃ := mul_le_mul_of_nonneg_left (grid_sin_lower hm)
    (show 0 ≤ (h m : ℝ) - j by exact sub_nonneg.mpr (by exact_mod_cast hu))
  linarith only [hh, ht, h₁, h₂, h₃, h₀, before_quarter hm₀ (le_refl (h m)), pi_gt_d2]

theorem twice_step (m : ℕ) : b m = 2 * a m := by
  unfold a b
  push_cast
  ring

theorem wronskian_lower (hm : 15 ≤ m) (hl : π / 4 ≤ b m * j) (hu : j ≤ h m) :
    -0.232 * sin (a m) ≤ cos (a m) * wronskian m j := by
  have hm₀ : 0 < m := by omega
  have ha : 0 < sin (a m) := by
    have he : a m = b m / 2 := by rw [twice_step]; ring
    have hb : b m < π := by
      simpa only [Nat.cast_one, mul_one] using grid_angle_lt (show 1 < m by omega)
    rw [he]
    exact sin_pos_of_pos_of_lt_pi (by unfold b; positivity) (by linarith only [hb, pi_pos])
  have h := mul_le_mul_of_nonneg_left (cot_sum_bound hm hl hu) ha.le
  rw [show sin (b m) = 2 * sin (a m) * cos (a m) by rw [twice_step, sin_two_mul]] at h
  rw [wronskian_eq hm₀ hu]
  linarith only [h]

private theorem cosine_gain (hm : 15 ≤ m) (hl : π / 4 ≤ b m * j) (hu : j + 1 ≤ h m) :
    0.232 * sin (a m) ≤ cos (a m) * 0.17 * (cos (b m * j) - cos (b m * (j + 1 : ℕ))) := by
  have hm₀ : 0 < m := by omega
  have ha : 0 < a m := by unfold a; positivity
  have ha' : a m ≤ 0.11 := by
    have hM : (30 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 30 ≤ 2 * m by omega)
    rw [a, div_le_iff₀ (by linarith)]
    linarith only [hM, pi_lt_d2]
  have hs := sin_pos_of_pos_of_lt_pi ha (by linarith only [ha', pi_gt_d2])
  have hc : 0.99 ≤ cos (a m) := by
    linarith only [one_sub_sq_div_two_le_cos (x := a m), pow_le_pow_left₀ ha.le ha' 2]
  have hb := before_quarter hm₀ hu
  have he : b m * (j + 1 : ℕ) = b m * j + 2 * a m := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← twice_step]
  rw [he] at hb ⊢
  have ht : 0.7 ≤ sin (b m * j + a m) := by
    have h₀ : 0.7 ≤ sin (π / 4) := by rw [sin_pi_div_four, ← cos_pi_div_four]; exact quarter_lower
    exact h₀.trans (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [pi_pos]) (by linarith only [hb, ha]) (by linarith only [hl, ha]))
  have hd : cos (b m * j) - cos (b m * j + 2 * a m) = 2 * sin (b m * j + a m) * sin (a m) := by
    rw [cos_sub_cos, show (b m * j + (b m * j + 2 * a m)) / 2 = b m * j + a m by ring,
      show (b m * j - (b m * j + 2 * a m)) / 2 = -a m by ring, sin_neg]
    ring
  rw [hd]
  linarith only [hs, mul_le_mul_of_nonneg_right
    (mul_le_mul hc ht (by norm_num) (by linarith only [hc])) hs.le]

theorem kernel_first_step (hm : 15 ≤ m) (hl : π / 4 ≤ b m * j) (hu : j + 1 ≤ h m)
    (hk : kernel (2 * m) j ≤ -0.17) :
    kernel (2 * m) j ≤ kernel (2 * m) (↑(j + 1 : ℕ) : ℤ) := by
  have hm₀ : 0 < m := by omega
  have hu' : j ≤ h m := by omega
  have h₁ := wronskian_lower hm hl hu'
  have h₂ := cosine_gain hm hl hu
  have h₃ := sub_nonneg.mpr (quarter_cos_le hm₀ (show j ≤ j + 1 by omega) hu)
  have hc : 0 < cos (a m) := by
    have he : a m = b m / 2 := by rw [twice_step]; ring
    have hb : b m < π := by
      simpa only [Nat.cast_one, mul_one] using grid_angle_lt (show 1 < m by omega)
    rw [he]
    exact cos_pos_of_mem_Ioo ⟨by have : 0 ≤ b m := by unfold b; positivity
                                 linarith only [this, pi_pos], by linarith only [hb]⟩
  unfold wronskian at h₁
  apply le_of_mul_le_mul_left _ (mul_pos hc (quarter_cos_pos hm₀ hu'))
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hk (mul_nonneg hc.le h₃)]

end Erdos1045.EvenTrial
