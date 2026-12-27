module

public import Diameter.Defs
public import Diameter.FrozenTransfer
public import Diameter.BoxConsequences
import Diameter.BuildAfterConvexSmall

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real Finset
open Tail (phase norm_phase phase_re phase_add)

variable {n m : ℕ} [NeZero n] [NeZero m] {s t : Fin (2 * m) → Bool}

theorem phase_close (i : Fin n) (h : 24 * i.val < n) : ‖phase i - 1‖ ≤ 0.262 := by
  have hi : 24 * (i.val : ℝ) < n := by exact_mod_cast h
  have ha : 2 * π * (i.val : ℝ) / n ≤ 0.262 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n) : (0 : ℝ) < n)]
    linarith only [hi, mul_le_mul_of_nonneg_right pi_lt_d4.le (Nat.cast_nonneg (α := ℝ) i.val)]
  have hb := Real.one_sub_sq_div_two_le_cos (x := 2 * π * (i.val : ℝ) / n)
  rw [← phase_re] at hb
  have hc := sq_norm (phase i)
  rw [norm_phase] at hc
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_norm, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linarith only [hb, hc, pow_le_pow_left₀ (by positivity) ha 2]

theorem phase_distance (i j : Fin n) (h : 24 * (j - i).val < n) :
    ‖phase i - phase j‖ ≤ 0.262 := by
  have he : phase (j - i) * phase i = phase j := by rw [← phase_add, sub_add_cancel]
  rw [norm_sub_rev, show phase j - phase i = (phase (j - i) - 1) * phase i by
    rw [sub_mul, he, one_mul], norm_mul, norm_phase, mul_one]
  exact phase_close _ h

def rawFirst (g : Fin n → ℝ) := ∑ i, phase i * (g i : ℂ)

theorem raw_add (u v : Fin n → ℝ) : rawFirst (u + v) = rawFirst u + rawFirst v := by
  simp only [rawFirst, Pi.add_apply, Complex.ofReal_add, mul_add, sum_add_distrib]

theorem raw_sub (u v : Fin n → ℝ) : rawFirst (u - v) = rawFirst u - rawFirst v := by
  simp only [rawFirst, Pi.sub_apply, Complex.ofReal_sub, mul_sub, sum_sub_distrib]

theorem raw_spike (i : Fin n) (x : ℝ) : rawFirst (Box.spike i x) = phase i * x := by
  rw [rawFirst, sum_eq_single i]
  · simp [Box.spike]
  · intro j _ hne
    simp [Box.spike, Ne.symm hne]
  · simp

theorem scaled_raw (s : Fin (2 * m) → Bool) : scaledFirst s = ‖rawFirst (Box.field s)‖ := by
  have hn : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [scaledFirst, ← first_coeff, Tail.first, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hn), ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  rfl

theorem raw_switch (hs : Word.Anti s) (i : Fin (2 * m)) :
    rawFirst (Box.field (Box.switch s i)) = rawFirst (Box.field s) +
      (1 - phase (Word.half m)) * phase i * (-2 * (Box.field s i : ℂ)) := by
  rw [Box.field_switch hs, raw_add, raw_sub, raw_spike, raw_spike, phase_add]
  push_cast
  ring

theorem raw_move (hs : Word.Anti s) (i j : Fin (2 * m))
    (hw : s i ≠ s j) (hd : 24 * (j - i).val < 2 * m) :
    rawFirst (Box.field (Box.switch (Box.switch s i) j)) - rawFirst (Box.field s) =
      (1 - phase (Word.half m)) * (phase i - phase j) * (-2 * (Box.field s i : ℂ)) := by
  have h₁ : j ≠ i := by rintro rfl; exact hw rfl
  have h₂ : j ≠ i + Word.half m := by
    intro hh
    rw [hh, add_sub_cancel_left, Word.val_half] at hd
    omega
  have he : Box.field (Box.switch s i) j = -Box.field s i := by
    simp only [Box.field, Box.switch, h₁, h₂, or_self, ite_false]
    cases hi : s i <;> cases hj : s j <;> simp_all
  rw [raw_switch (Box.anti_switch hs i), raw_switch hs, he]
  push_cast
  ring

theorem short_move (hm : 64 ≤ m) (hs : Word.Anti s) (h : Box.ShortMove s t) :
    scaledFirst s ≤ scaledFirst t + 1.65 := by
  obtain ⟨i, j, _, hd, hw, rfl⟩ := h
  rw [scaled_raw, scaled_raw, ← sub_le_iff_le_add']
  apply (norm_sub_norm_le _ _).trans
  rw [norm_sub_rev, raw_move hs i j hw hd, norm_mul, norm_mul, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs]
  have h₁ : ‖1 - phase (Word.half m)‖ ≤ 2 := by
    simpa only [norm_one, norm_phase, one_add_one_eq_two] using norm_sub_le (1 : ℂ) (phase (Word.half m))
  have h₂ := phase_distance i j hd
  have h₃ : |Box.field s i| ≤ 1.571 := by
    have hh := (amplitude_bounds (show 128 ≤ 2 * m by omega)).2
    have hp := Box.amplitude_pos (n := 2 * m) (by omega)
    unfold Box.field
    split <;> simpa only [abs_neg, abs_of_pos hp] using hh
  have h₄ : ‖(2 : ℂ)‖ ≤ 2 := by norm_num
  calc
    _ ≤ (2 : ℝ) * 0.262 * (2 * 1.571) := by gcongr
    _ ≤ _ := by norm_num

end Erdos1045.Frozen
