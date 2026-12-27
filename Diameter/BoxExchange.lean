module

public import Diameter.Defs
public import Diameter.BoxFlux

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Finset Word
open scoped Fin.NatCast

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool}

/-- Signs in a half-period, with the preceding plus at index zero. -/
def signs (s : Fin (2 * m) → Bool) : ℕ → ℝ
  | 0 => 1
  | k + 1 => if s (k : Fin (2 * m)) then 1 else -1

theorem signs_lower (s : Fin (2 * m) → Bool) (k : ℕ) : -1 ≤ signs s k := by
  cases k with
  | zero => norm_num [signs]
  | succ k => rw [signs]; split <;> norm_num

theorem signs_upper (s : Fin (2 * m) → Bool) (k : ℕ) : signs s k ≤ 1 := by
  cases k with
  | zero => norm_num [signs]
  | succ k => rw [signs]; split <;> norm_num

theorem n_T_signs (hs : Anti s) (j : ℕ) (hj : j < 2 * m) :
    ((2 * m : ℕ) : ℝ) * T (field s) (j : Fin (2 * m)) =
      4 * amplitude (2 * m) * convolution m (signs s) j := by
  rw [n_mul_T _ (field_half hs), Fin.val_natCast, Nat.mod_eq_of_lt hj, convolution]
  simp only [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [field, signs]
  split <;> ring

theorem n_T_switch (hs : Anti s) (i j : Fin (2 * m)) :
    ((2 * m : ℕ) : ℝ) * T (field (switch s i)) j =
      ((2 * m : ℕ) : ℝ) * T (field s) j -
      8 * field s i * kernel (2 * m) ((j.val : ℤ) - i.val) := by
  have hm := NeZero.pos m
  have hp : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have h : potential (matrix (2 * m)) (field (switch s i)) j =
      potential (matrix (2 * m)) (field s) j -
      4 * matrix (2 * m) j i * field s i := by
    rw [field_switch hs]
    have h₀ (f g : Fin (2 * m) → ℝ) :
        potential (matrix (2 * m)) (f + g) j =
          potential (matrix (2 * m)) f j + potential (matrix (2 * m)) g j := by
      simp only [potential, Pi.add_apply, mul_add, sum_add_distrib]
    have h₁ (f g : Fin (2 * m) → ℝ) :
        potential (matrix (2 * m)) (f - g) j =
          potential (matrix (2 * m)) f j - potential (matrix (2 * m)) g j := by
      simp only [potential, Pi.sub_apply, mul_sub, sum_sub_distrib]
    rw [h₀, h₁, potential_spike, potential_spike, matrix_half_right]
    ring
  rw [T, T, h, show matrix (2 * m) j i =
    kernel (2 * m) ((j.val : ℤ) - i.val) / ((2 * m : ℕ) : ℝ) ^ 2 by rfl]
  field_simp
  ring

theorem exchange_gain (hs : Anti s) (i j : Fin (2 * m)) (hi : s i = false)
    (hj : s j = true) (hij : j ≠ i + half m) :
    scaledGain s (switch (switch s i) j) =
      4 * amplitude (2 * m) *
        (((2 * m : ℕ) : ℝ) * T (field s) i - ((2 * m : ℕ) : ℝ) * T (field s) j) +
      32 * amplitude (2 * m) ^ 2 *
        (kernel (2 * m) 0 - kernel (2 * m) ((j.val : ℤ) - i.val)) := by
  have hne : j ≠ i := fun h => by subst j; simp [hi] at hj
  have h₁ := switch_gain hs i
  have h₂ := switch_gain (anti_switch hs i) j
  have h₃ := n_T_switch hs i j
  have hi' : field s i = -amplitude (2 * m) := by simp [field, hi]
  have hj' : field (switch s i) j = amplitude (2 * m) := by simp [field, switch, hne, hij, hj]
  rw [hi'] at h₁ h₃
  rw [hj'] at h₂
  unfold scaledGain
  linear_combination h₁ + h₂ - 4 * amplitude (2 * m) * h₃

theorem exchange_block (hs : Anti s) {u v : ℕ} (huv : u < v) (hvm : v < m)
    (hu : signs s (u + 1) = -1) (hv : signs s (v + 1) = 1)
    (hx : signs s m = -1)
    (hd : ∀ j, u ≤ j → j < v → flux (weights m j) (signs s) m ≤
      -0.332 + 2 * weights m j (u + 1) - 2 * weights m j (v + 1)) :
    13 < scaledGain s (switch (switch s (u : Fin (2 * m))) (v : Fin (2 * m))) := by
  have h₁ : s (u : Fin (2 * m)) = false := by
    rw [signs] at hu
    cases h : s (u : Fin (2 * m)) <;> simp [h] at hu ⊢
    linarith
  have h₂ : s (v : Fin (2 * m)) = true := by
    rw [signs] at hv
    cases h : s (v : Fin (2 * m)) <;> simp [h] at hv ⊢
    linarith
  have h₃ : (u : Fin (2 * m)).val = u :=
    (Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
  have h₄ : (v : Fin (2 * m)).val = v :=
    (Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
  have h₅ : (v : Fin (2 * m)) ≠ (u : Fin (2 * m)) + half m := by
    intro h
    have hh := congrArg Fin.val h
    rw [h₄, val_add_half, h₃] at hh
    split at hh <;> omega
  rw [exchange_gain hs _ _ h₁ h₂ h₅, n_T_signs hs u (by omega), n_T_signs hs v (by omega),
    h₃, h₄, ← Nat.cast_sub huv.le]
  have he := block_drop huv (show signs s m = -signs s 0 from hx) hd
  have ht := mul_le_mul_of_nonneg_left he (sq_nonneg (amplitude (2 * m)))
  have ha := amplitude_lb (n := 2 * m) (by omega)
  have ha' : (1.57 : ℝ) ^ 2 < amplitude (2 * m) ^ 2 := by nlinarith
  linarith

theorem short_of_block {u v : ℕ} (huv : u < v) (hd : 12 * v < m)
    (hu : signs s (u + 1) = -1) (hv : signs s (v + 1) = 1) :
    ShortMove s (switch (switch s (u : Fin (2 * m))) (v : Fin (2 * m))) := by
  have h : ((v : Fin (2 * m)) - (u : Fin (2 * m))).val = v - u := by
    have hu' : (u : Fin (2 * m)).val = u :=
      (Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
    have hv' : (v : Fin (2 * m)).val = v :=
      (Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
    have hh : (u : Fin (2 * m)) ≤ (v : Fin (2 * m)) := by
      change (u : Fin (2 * m)).val ≤ (v : Fin (2 * m)).val
      rw [hu', hv']
      exact huv.le
    rw [Fin.sub_val_of_le hh, hu', hv']
  refine ⟨_, _, by rw [h]; omega, by rw [h]; omega, ?_, rfl⟩
  intro he
  rw [signs, he] at hu
  rw [signs] at hv
  linarith

theorem ShortMove.unshift {s t : Fin (2 * m) → Bool} (k : Fin (2 * m))
    (h : ShortMove (fun i => s (i + k)) t) :
    ∃ t', ShortMove s t' ∧ score t' = score t := by
  obtain ⟨i, j, hd, hj, hi, rfl⟩ := h
  refine ⟨switch (switch s (i + k)) (j + k), ⟨i + k, j + k, ?_, ?_, hi, rfl⟩, ?_⟩
  · simpa only [add_sub_add_right_eq_sub] using hd
  · simpa only [add_sub_add_right_eq_sub] using hj
  · rw [switch_shift, switch_shift, score_shift]

end Erdos1045.Box
