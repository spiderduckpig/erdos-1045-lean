module

public import Diameter.WordJointPop
public import Diameter.FiltersWord
public import Diameter.SecantFrame
import Diameter.BuildAfterPerimeterActive

/-!
# Negacyclic autocorrelation of a half-word

The kth coefficient uses a comparison of two packed words. Shifting across
the half-period reverses each wrapped sign, exactly as in the matrix entries.
-/

@[expose] public section

namespace Erdos1045.Word.Joint

open Finset Filters
open scoped Fin.NatCast

def accumulate (m x : ℕ) (U : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | b+1, k, y =>
    accumulate m x U b (k+1) (turn m y) + U k * correlate m x y

def value (m x : ℕ) (U : ℕ → ℤ) : ℤ := accumulate m x U m 0 x

private theorem accumulate_eq (m x : ℕ) (U : ℕ → ℤ) (b k : ℕ) :
    accumulate m x U b k (turns m x k) =
      ∑ i ∈ range b, U (k+i) * correlate m x (turns m x (k+i)) := by
  induction b generalizing k with
  | zero => simp [accumulate]
  | succ b ih =>
    rw [accumulate, show turn m (turns m x k) = turns m x (k+1) by rfl, ih, sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

theorem value_eq (m x : ℕ) (U : ℕ → ℤ) :
    value m x U = ∑ k : Fin m, U k.val * correlate m x (turns m x k.val) := by
  simpa only [value, turns, Nat.zero_add, ← Fin.sum_univ_eq_sum_range] using accumulate_eq m x U m 0

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem sign_bit (x : ℕ) (i : Fin m) :
    Secant.sign (word m x) i = if x.testBit i.val then -1 else 1 := by
  rw [Secant.sign, word_low (show (Secant.slot i).val < m from i.isLt)]
  change (if !x.testBit i.val then (1:ℝ) else -1) = _
  cases x.testBit i.val <;> simp

omit [NeZero m] in
theorem correlate_eq (x y : ℕ) :
    (correlate m x y : ℝ) =
      ∑ i : Fin m, Secant.sign (word m x) i * Secant.sign (word m y) i := by
  have hb (i : Fin m) :
      Secant.sign (word m x) i * Secant.sign (word m y) i =
        1 - 2 * (((x ^^^ y).testBit i.val).toNat : ℝ) := by
    rw [sign_bit, sign_bit, Nat.testBit_xor]
    cases x.testBit i.val <;> cases y.testBit i.val <;> norm_num
  simp_rw [hb]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, correlate, count_eq]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range]

omit [NeZero m] in
theorem entry_add (U : ℕ → ℤ) (i k : Fin m) :
    entry U i (i + k) = if i.val + k.val < m then U k.val else -U k.val := by
  rw [entry, Fin.val_add_eq_ite]
  by_cases h : i.val + k.val < m
  · rw [ite_eq_right (not_le.mpr h), ite_eq_left (Nat.le_add_right _ _),
      ite_eq_left h, Nat.add_sub_cancel_left]
  · rw [ite_eq_left (le_of_not_gt h), ite_eq_right (by omega : ¬i.val ≤ i.val + k.val - m),
      ite_eq_right h, show m + (i.val + k.val - m) - i.val = k.val by omega]

theorem slot_add (i k : Fin m) :
    Secant.slot i + (k.val : Fin (2 * m)) =
      if i.val + k.val < m then Secant.slot (i+k) else Secant.slot (i+k) + half m := by
  have hk : (k.val : Fin (2 * m)).val = k.val := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : k.val < 2*m)]
  have hs (j : Fin m) : (Secant.slot j).val = j.val := rfl
  have hl : (Secant.slot i).val + (k.val : Fin (2 * m)).val < 2*m := by
    rw [hs, hk]
    omega
  apply Fin.ext
  rw [Fin.val_add_eq_of_add_lt hl, hk, hs]
  split
  · rw [hs, Fin.val_add_eq_ite]
    split <;> omega
  · rw [val_add_half, hs, Fin.val_add_eq_ite]
    split_ifs <;> omega

theorem term_eq (x : ℕ) (hx : x < 2 ^ m) (U : ℕ → ℤ) (i k : Fin m) :
    (U k.val : ℝ) * (Secant.sign (word m x) i *
      Secant.sign (word m (turns m x k.val)) i) =
    (entry U i (i+k) : ℝ) * Secant.sign (word m x) i * Secant.sign (word m x) (i+k) := by
  simp only [Secant.sign, word_turns hx, slot_add, entry_add]
  by_cases h : i.val + k.val < m
  · simp only [ite_eq_left h, mul_assoc]
  · simp only [ite_eq_right h, Int.cast_neg]
    rw [anti_word m x (Secant.slot (i+k))]
    cases word m x (Secant.slot (i+k)) <;> cases word m x (Secant.slot i) <;> simp

theorem eval (_hm : m ≤ 63) (x : ℕ) (hx : x < 2 ^ m) (U : ℕ → ℤ) :
    (value m x U : ℝ) = ∑ i : Fin m, ∑ j : Fin m,
      (entry U i j : ℝ) * Secant.sign (word m x) i * Secant.sign (word m x) j := by
  rw [value_eq, Int.cast_sum]
  simp only [Int.cast_mul, correlate_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact Fintype.sum_equiv (Equiv.addLeft i) _ _ (term_eq x hx U i)

theorem eval_div (hm : m ≤ 63) (x : ℕ) (hx : x < 2 ^ m) (U : ℕ → ℤ) (D : ℕ) :
    (value m x U : ℝ) / (D : ℝ) = ∑ i : Fin m, ∑ j : Fin m,
      (entry U i j : ℝ) / (D : ℝ) * Secant.sign (word m x) i * Secant.sign (word m x) j := by
  simp only [eval hm x hx U, sum_div, div_mul_eq_mul_div]

end Erdos1045.Word.Joint
