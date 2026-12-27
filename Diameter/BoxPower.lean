module

public import Diameter.Defs
public import Diameter.BoxTriple
public import Diameter.BoxFourier
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Word Finset Real
open scoped Fin.NatCast

theorem wave_add (n l : ℕ) (i j : ℤ) :
    wave n l (i + j) = wave n l i + wave n l j := by
  simp [wave, mul_add]

theorem wave_step (n l a : ℕ) :
    wave n l (↑(a + 1) : ℤ) = wave n l a + angle n l + angle n l := by
  unfold wave
  push_cast
  ring

theorem cos_interval (n l a b : ℕ) :
    2 * sin (angle n l) *
      (∑ k ∈ range b, cos (wave n l (↑(a + k) : ℤ) + angle n l)) =
      sin (wave n l (↑(a + b) : ℤ)) - sin (wave n l a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, mul_add, ih, ← add_assoc a b 1, wave_step]
    have h := sin_sub (wave n l (↑(a + b) : ℤ) + angle n l) (angle n l)
    rw [add_sub_cancel_right] at h
    rw [sin_add (wave n l (↑(a + b) : ℤ) + angle n l)]
    linarith

theorem sin_interval (n l a b : ℕ) :
    2 * sin (angle n l) *
      (∑ k ∈ range b, sin (wave n l (↑(a + k) : ℤ) + angle n l)) =
      cos (wave n l a) - cos (wave n l (↑(a + b) : ℤ)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, mul_add, ih, ← add_assoc a b 1, wave_step]
    have h := cos_sub (wave n l (↑(a + b) : ℤ) + angle n l) (angle n l)
    rw [add_sub_cancel_right] at h
    rw [cos_add (wave n l (↑(a + b) : ℤ) + angle n l)]
    linarith

def moment {n : ℕ} (f : Fin n → ℝ) (l : ℕ) (q : ℝ → ℝ) : ℝ :=
  ∑ i, q (wave n l i.val + angle n l) * f i

theorem moment_norm {n : ℕ} (f : Fin n → ℝ) (l : ℕ) :
    power f l = (moment f l cos ^ 2 + moment f l sin ^ 2) / (n : ℝ) ^ 2 := by
  unfold power moment
  have h (i : Fin n) :
      cos (wave n l i.val + angle n l) * f i =
      cos (angle n l) * (cos (wave n l i.val) * f i) -
      sin (angle n l) * (sin (wave n l i.val) * f i) := by rw [cos_add]; ring
  have h' (i : Fin n) :
      sin (wave n l i.val + angle n l) * f i =
      cos (angle n l) * (sin (wave n l i.val) * f i) +
      sin (angle n l) * (cos (wave n l i.val) * f i) := by rw [sin_add]; ring
  simp only [h, h', sum_add_distrib, sum_sub_distrib, ← mul_sum]
  congr 1
  linear_combination -((∑ i, cos (wave n l i.val) * f i) ^ 2 +
      (∑ i, sin (wave n l i.val) * f i) ^ 2) * sin_sq_add_cos_sq (angle n l)

variable {m l a b c : ℕ} [NeZero m]

theorem wave_half_apply (q : ℝ → ℝ) (h : ∀ x, q (x + (l : ℝ) * π) = -q x)
    (i : Fin (2 * m)) :
    q (wave (2 * m) l (i + half m).val + angle (2 * m) l) =
      -q (wave (2 * m) l i.val + angle (2 * m) l) := by
  rw [val_add_half]
  split
  · rw [Nat.cast_add, wave_add, wave_half (NeZero.pos m), add_right_comm, h]
  · rw [Nat.cast_sub (by omega), wave_sub, wave_half (NeZero.pos m)]
    have hh := h (wave (2 * m) l i.val - (l : ℝ) * π + angle (2 * m) l)
    rw [show wave (2 * m) l i.val - (l : ℝ) * π + angle (2 * m) l + (l : ℝ) * π =
      wave (2 * m) l i.val + angle (2 * m) l by ring] at hh
    rw [hh, neg_neg]

theorem triple_moment (hab : a + b ≤ m) (q : ℝ → ℝ)
    (h : ∀ x, q (x + (l : ℝ) * π) = -q x) :
    moment (field (triple m a b)) l q =
      2 * (amplitude (2 * m) *
        (∑ k ∈ range m, q (wave (2 * m) l (↑(0 + k) : ℤ) + angle (2 * m) l)) -
        2 * amplitude (2 * m) *
        ∑ k ∈ range b, q (wave (2 * m) l (↑(a + k) : ℤ) + angle (2 * m) l)) := by
  rw [moment, sum_half _ (by
    intro i
    rw [field_half (anti_triple m a b), wave_half_apply q h, neg_mul_neg])]
  simp only [Nat.zero_add]
  rw [← run_sum hab (fun k => q (wave (2 * m) l k + angle (2 * m) l))]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  simp [field, triple, extend, Nat.mod_eq_of_lt (show k < 2 * m by omega), hk']

theorem triple_cos (hab : a + b ≤ m) (hl : Odd l) :
    2 * sin (angle (2 * m) l) * moment (field (triple m a b)) l cos =
      4 * amplitude (2 * m) * (sin (wave (2 * m) l a) -
        sin (wave (2 * m) l (↑(a + b) : ℤ))) := by
  rw [triple_moment hab cos (l := l) (by
    intro x; rw [cos_add_nat_mul_pi, hl.neg_one_pow, neg_one_mul])]
  have h₁ := cos_interval (2 * m) l 0 m
  have h₂ := cos_interval (2 * m) l a b
  rw [zero_add m, wave_half (NeZero.pos m), sin_nat_mul_pi,
    show wave (2 * m) l (↑(0 : ℕ) : ℤ) = 0 by simp [wave], sin_zero] at h₁
  linear_combination 2 * amplitude (2 * m) * h₁ - 4 * amplitude (2 * m) * h₂

theorem triple_sin (hab : a + b ≤ m) (hl : Odd l) :
    2 * sin (angle (2 * m) l) * moment (field (triple m a b)) l sin =
      4 * amplitude (2 * m) * (1 - cos (wave (2 * m) l a) +
        cos (wave (2 * m) l (↑(a + b) : ℤ))) := by
  rw [triple_moment hab sin (l := l) (by
    intro x; rw [sin_add_nat_mul_pi, hl.neg_one_pow, neg_one_mul])]
  have h₁ := sin_interval (2 * m) l 0 m
  have h₂ := sin_interval (2 * m) l a b
  rw [zero_add m, wave_half (NeZero.pos m), cos_nat_mul_pi, hl.neg_one_pow,
    show wave (2 * m) l (↑(0 : ℕ) : ℤ) = 0 by simp [wave], cos_zero] at h₁
  linear_combination 2 * amplitude (2 * m) * h₁ - 4 * amplitude (2 * m) * h₂

theorem triple_trig (h : a + b + c = m) (hl : Odd l) :
    (sin (wave (2 * m) l a) - sin (wave (2 * m) l (↑(a + b) : ℤ))) ^ 2 +
    (1 - cos (wave (2 * m) l a) + cos (wave (2 * m) l (↑(a + b) : ℤ))) ^ 2 =
      3 - 2 * (cos (wave (2 * m) l a) + cos (wave (2 * m) l b) + cos (wave (2 * m) l c)) := by
  have h₁ : wave (2 * m) l b =
      wave (2 * m) l (↑(a + b) : ℤ) - wave (2 * m) l a := by
    rw [Nat.cast_add, wave_add]
    ring
  have h₂ : cos (wave (2 * m) l c) = -cos (wave (2 * m) l (↑(a + b) : ℤ)) := by
    rw [show (c : ℤ) = (m : ℤ) - ↑(a + b) by omega, wave_sub,
      wave_half (NeZero.pos m), cos_nat_mul_pi_sub, hl.neg_one_pow, neg_one_mul]
  rw [h₁, cos_sub, h₂]
  linear_combination sin_sq_add_cos_sq (wave (2 * m) l a) +
    sin_sq_add_cos_sq (wave (2 * m) l (↑(a + b) : ℤ))

theorem power_triple (h : a + b + c = m) (hl : Odd l) (hn : l < 2 * m) :
    power (field (triple m a b)) l =
      4 * amplitude (2 * m) ^ 2 / (((2 * m : ℕ) : ℝ) ^ 2 * sin (angle (2 * m) l) ^ 2) *
        (3 - 2 * (cos (wave (2 * m) l a) + cos (wave (2 * m) l b) +
          cos (wave (2 * m) l c))) := by
  have hm := NeZero.pos m
  have hp : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hs := sin_angle_pos (show 0 < l by obtain ⟨k, hk⟩ := hl; omega) hn
  have h₁ := congrArg (fun x : ℝ => x ^ 2) (triple_cos (show a + b ≤ m by omega) hl)
  have h₂ := congrArg (fun x : ℝ => x ^ 2) (triple_sin (show a + b ≤ m by omega) hl)
  rw [moment_norm, ← triple_trig h hl]
  field_simp
  linarith

theorem power_runs {s : Fin (2 * m) → Bool} (hr : Runs s a b) (h : a + b + c = m)
    (hl : Odd l) (hn : l < 2 * m) :
    power (field s) l =
      4 * amplitude (2 * m) ^ 2 / (((2 * m : ℕ) : ℝ) ^ 2 * sin (angle (2 * m) l) ^ 2) *
        (3 - 2 * (cos (wave (2 * m) l a) + cos (wave (2 * m) l b) +
          cos (wave (2 * m) l c))) := by
  obtain ⟨t, ht⟩ := hr
  rw [← power_shift (field s) t, show (fun i => field s (i + t)) = field (triple m a b) by
    funext i; simp [field, ht]]
  exact power_triple h hl hn

end Erdos1045.Box
