module

public import Diameter.FourierBounds
import Diameter.BuildAfterGraphConstantsData

/-!
# Real-part projection on all chord frequencies
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace Erdos1045.Spectral

/-- Weight paid by the real chord energy at an interior frequency. -/
def alpha (n l : ℕ) : ℝ :=
  if 2 ≤ l ∧ l + 2 ≤ n then (n : ℝ) / (l * (n - (l : ℝ)) + 1) else 0

/-- Edge multiplier for the projection inequality. -/
def J (n l : ℕ) : ℝ :=
  if 2 ≤ l ∧ l + 2 ≤ n then (1 + alpha n l) * g n l
  else if l = 0 then 0 else 1 / 2

theorem alpha_bounds {n l : ℕ} (hl : 2 ≤ l) (hn : l + 2 ≤ n) :
    0 < alpha n l ∧ alpha n l < 1 := by
  have h1 : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have h2 : (l : ℝ) + 1 < n := by exact_mod_cast (show l + 1 < n by omega)
  have hN : (0 : ℝ) < n := by linarith
  have h3 : (n : ℝ) < l * (n - (l : ℝ)) + 1 := by
    nlinarith only [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]
  rw [alpha, ite_eq_left ⟨hl, hn⟩]
  exact ⟨div_pos hN (hN.trans h3), (div_lt_one (hN.trans h3)).mpr h3⟩

theorem alpha_nonneg (n l : ℕ) : 0 ≤ alpha n l := by
  by_cases h : 2 ≤ l ∧ l + 2 ≤ n
  · exact (alpha_bounds h.1 h.2).1.le
  rw [alpha, ite_eq_right h]

theorem J_nonneg (n l : ℕ) : 0 ≤ J n l := by
  unfold J
  split
  · exact mul_nonneg (add_nonneg zero_le_one (alpha_nonneg _ _)) (g_nonneg _ _)
  split <;> norm_num

theorem alpha_ratio {n l : ℕ} (hl : 2 ≤ l) (hn : l + 2 ≤ n) :
    (1 - alpha n l) * (1 + 2 * n / (((l : ℝ) - 1) * (n - (l : ℝ) - 1))) =
      1 + alpha n l := by
  have ha : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hb : (l : ℝ) + 1 < n := by exact_mod_cast (show l + 1 < n by omega)
  have h₁ : (l : ℝ) - 1 ≠ 0 := by linarith
  have h₂ : (n : ℝ) - l - 1 ≠ 0 := by linarith
  have h₃ : (l : ℝ) * (n - (l : ℝ)) + 1 ≠ 0 := by
    exact (add_pos (mul_pos (by linarith) (by linarith)) zero_lt_one).ne'
  rw [alpha, ite_eq_left ⟨hl, hn⟩]
  field_simp
  ring

theorem J_le_alpha {n l : ℕ} (hl : 2 ≤ l) (hn : l + 2 ≤ n) :
    J n l ≤ alpha n l := by
  have ha : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hb : (l : ℝ) + 1 < n := by exact_mod_cast (show l + 1 < n by omega)
  have h₂ : (n : ℝ) - l + 1 ≠ 0 := by linarith
  have h₃ : (l : ℝ) * (n - (l : ℝ)) + 1 ≠ 0 := by
    exact (add_pos (mul_pos (by linarith) (by linarith)) zero_lt_one).ne'
  rw [J, ite_eq_left ⟨hl, hn⟩]
  refine (mul_le_mul_of_nonneg_left (g_upper hl hn)
    (add_nonneg zero_le_one (alpha_nonneg _ _))).trans_eq ?_
  rw [alpha, ite_eq_left ⟨hl, hn⟩]
  field_simp
  ring

theorem alpha_reflect {n l : ℕ} (hl : l ≤ n) : alpha n (n-l) = alpha n l := by
  by_cases h : 2 ≤ l ∧ l + 2 ≤ n
  · rw [alpha, alpha, ite_eq_left (by omega : 2 ≤ n-l ∧ n-l+2 ≤ n), ite_eq_left h,
      Nat.cast_sub hl, sub_sub_cancel, mul_comm]
  rw [alpha, alpha, ite_eq_right (by omega : ¬(2 ≤ n-l ∧ n-l+2 ≤ n)), ite_eq_right h]

theorem J_reflect {n l : ℕ} [NeZero n] (hl : 0 < l) (hn : l < n) :
    J n (n-l) = J n l := by
  by_cases h : 2 ≤ l ∧ l + 2 ≤ n
  · rw [J, J, ite_eq_left (by omega : 2 ≤ n-l ∧ n-l+2 ≤ n), ite_eq_left h,
      alpha_reflect hn.le, g_reflect hn.le]
  rw [J, J, ite_eq_right (by omega : ¬(2 ≤ n-l ∧ n-l+2 ≤ n)), ite_eq_right h,
    ite_eq_right (by omega : n-l ≠ 0), ite_eq_right hl.ne']

variable {n : ℕ} [NeZero n]

theorem modeI_zero (z : ZMod n → ℂ) (hm : (hat z 1).im = 0) : modeI z 0 = 0 := by
  have he (a : ZMod n) (ha : a ≠ 0) : imHat (chord z a) 0 = 0 := by
    have h := two_imHat_mul_I (chord z a) 0
    rw [neg_zero, hat_chord_zero z ha, Complex.conj_eq_iff_im.mpr hm, sub_self] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)).resolve_right
      Complex.I_ne_zero
  unfold modeI
  rw [sum_eq_zero, mul_zero]
  intro a ha
  rw [he a (mem_erase.mp ha).1, norm_zero, zero_pow (by decide : 2 ≠ 0)]

theorem modeI_first (z : ZMod n → ℂ) (hn : 6 ≤ n) :
    modeI z 1 ≤ (n : ℝ) ^ 2 / 2 * (1 / 2) * ‖imHat (chord z 1) 1‖ ^ 2 := by
  have h1 := one_ne_zero_of_lt (by omega : 1 < n)
  have hv : (1 : ZMod n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have hsub := modeI_sub_modeX z h1
  rw [hv, g_one, mul_zero, zero_mul] at hsub
  have hadd := modeX_add_modeI z 1
  rw [modeMass_neg_one, add_zero, modeMass_eq_edge z (by omega : (1 : ZMod n).val + 1 < n),
    hv, hat_re_add_im, edge_closure z (by omega),
    ← two_mul (imHat (chord z 1) 1 * Complex.I), norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_ofNat] at hadd
  have hb := mul_le_mul_of_nonneg_right (b_two n hn)
    (show 0 ≤ (n : ℝ) ^ 2 * ‖imHat (chord z 1) 1‖ ^ 2 by positivity)
  norm_num at hadd
  linarith only [hadd, hsub, hb]

theorem modeMass_bounds (z : ZMod n → ℂ) {l : ZMod n} (hl : 2 ≤ l.val)
    (hn : l.val + 2 ≤ n) :
    (n : ℝ) * g n l.val * ‖hat (chord z 1) l‖ ^ 2 ≤ modeMass z l ∧
    modeMass z l ≤
      (n : ℝ) * (g n l.val * (1 + 2 * n / (((l.val : ℝ) - 1) * (n - (l.val : ℝ) - 1)))) *
        ‖hat (chord z 1) l‖ ^ 2 := by
  rw [modeMass_eq_edge z (by omega)]
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g_le_b hl hn)
    (by positivity)) (sq_nonneg _), mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (b_upper hl hn) (by positivity)) (sq_nonneg _)⟩

theorem neg_val {l : ZMod n} (hl : l ≠ 0) : (-l).val = n - l.val := by
  let _ : NeZero l := ⟨hl⟩
  exact ZMod.val_neg_of_ne_zero l

/-- Averaging the positive energy multipliers over opposite modes. -/
theorem mode_pair_bounds (z : ZMod n → ℂ) {l : ZMod n} (hl : 2 ≤ l.val)
    (hn : l.val + 2 ≤ n) :
    (n : ℝ) ^ 2 / 2 * g n l.val *
      (‖reHat (chord z 1) l‖ ^ 2 + ‖imHat (chord z 1) l‖ ^ 2) ≤ modeX z l + modeI z l ∧
    modeX z l + modeI z l ≤
      (n : ℝ) ^ 2 / 2 * g n l.val *
        (1 + 2 * n / (((l.val : ℝ) - 1) * (n - (l.val : ℝ) - 1))) *
        (‖reHat (chord z 1) l‖ ^ 2 + ‖imHat (chord z 1) l‖ ^ 2) := by
  have hl' : l ≠ 0 := fun e ↦ by rw [(ZMod.val_eq_zero _).mpr e] at hl; omega
  have hv := neg_val hl'
  have hpos := modeMass_bounds z hl hn
  have hneg := modeMass_bounds z (by omega : 2 ≤ (-l).val) (by omega)
  rw [hv, g_reflect l.val_lt.le, Nat.cast_sub l.val_lt.le, sub_sub_cancel,
    mul_comm ((n : ℝ) - l.val - 1) ((l.val : ℝ) - 1)] at hneg
  rw [modeX_add_modeI]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hpos.1 hneg.1)
      (by positivity : (0 : ℝ) ≤ n / 4))
    rw [← mul_add, norm_hat_opposite]
    exact le_of_eq (by ring)
  · refine (mul_le_mul_of_nonneg_left (add_le_add hpos.2 hneg.2)
      (by positivity : (0 : ℝ) ≤ n / 4)).trans_eq ?_
    rw [← mul_add, norm_hat_opposite]
    ring

/-- The real-part projection bound at a single interior frequency. -/
theorem modeI_interior (z : ZMod n → ℂ) {l : ZMod n} (hl : 2 ≤ l.val)
    (hn : l.val + 2 ≤ n) :
    modeI z l ≤ alpha n l.val * modeX z l +
        (n : ℝ) ^ 2 / 2 * J n l.val * ‖imHat (chord z 1) l‖ ^ 2 := by
  have hl' : l ≠ 0 := fun e ↦ by rw [(ZMod.val_eq_zero _).mpr e] at hl; omega
  have hs := mul_le_mul_of_nonneg_left (mode_pair_bounds z hl hn).2
    (sub_nonneg.mpr (alpha_bounds hl hn).2.le)
  have hd := congrArg (fun x : ℝ ↦ (1 + alpha n l.val) * x) (modeI_sub_modeX z hl')
  have hr := congrArg (fun x : ℝ ↦ (n : ℝ) ^ 2 / 2 * g n l.val * x *
    (‖reHat (chord z 1) l‖ ^ 2 + ‖imHat (chord z 1) l‖ ^ 2)) (alpha_ratio hl hn)
  rw [J, ite_eq_left ⟨hl, hn⟩]
  linarith only [hs, hd, hr]

theorem modeI_le (z : ZMod n → ℂ) (hn : 6 ≤ n) (hm : (hat z 1).im = 0) (l : ZMod n) :
    modeI z l ≤ alpha n l.val * modeX z l +
        (n : ℝ) ^ 2 / 2 * J n l.val * ‖imHat (chord z 1) l‖ ^ 2 := by
  by_cases h : 2 ≤ l.val ∧ l.val + 2 ≤ n
  · exact modeI_interior z h.1 h.2
  rw [alpha, J, ite_eq_right h, ite_eq_right h, zero_mul, zero_add]
  by_cases h0 : l = 0
  · rw [h0, modeI_zero z hm, ZMod.val_zero, ite_eq_left rfl, mul_zero, zero_mul]
  rw [ite_eq_right (mt (ZMod.val_eq_zero _).mp h0)]
  rcases eq_one_or_neg_one h0 h with he | he
  · rw [he]
    exact modeI_first z hn
  rw [he, modeI_neg, imHat_neg, RCLike.norm_conj]
  exact modeI_first z hn

/-- Real-part projection on the full chord array. -/
theorem projection (z : ZMod n → ℂ) (hn : 6 ≤ n) (hm : (hat z 1).im = 0) :
    imagEnergy z ≤ (∑ l : ZMod n, alpha n l.val * modeX z l) +
      (n : ℝ) ^ 2 / 2 * ∑ l : ZMod n, J n l.val * ‖imHat (chord z 1) l‖ ^ 2 := by
  rw [← sum_modeI, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun l _ ↦ ?_
  rw [← mul_assoc]
  exact modeI_le z hn hm l

end Erdos1045.Spectral
