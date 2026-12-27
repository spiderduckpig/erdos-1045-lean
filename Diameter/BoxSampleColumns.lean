module

public import Diameter.Defs
public import Diameter.BoxSampleV
public import Diameter.BoxFourier
import Diameter.BuildAfterRegularEffective

@[expose] public section

namespace Erdos1045.Box.Cert

open Filters Filters.Grid Finset Real Word
open scoped Fin.NatCast

structure Columns where
  re : List ℤ
  im : List ℤ

def columnsCheck (m : ℕ) (t : Columns) : Bool :=
  decide ((halfAngle (2*m)).cos 20).Away &&
  (List.range m).all fun i =>
    fits (t.re.getD i 0) (amp (2*m) * qCos (2*m) i) &&
    fits (t.im.getD i 0) (amp (2*m) * qSin (2*m) (2*i))

def entries (m : ℕ) (f : ℝ → ℝ) (t : List ℤ) : Prop :=
  ∀ i < m, |(t.getD i 0 : ℝ) -
    (unit : ℝ) * (amplitude (2*m) * f (wave (2*m) 1 i))| ≤ 1

theorem columns_sound {m : ℕ} {t : Columns} (hc : columnsCheck m t = true) :
    entries m cos t.re ∧ entries m sin t.im := by
  rw [columnsCheck, Bool.and_eq_true] at hc
  have ha := amp_holds _ (of_decide_eq_true hc.1)
  constructor
  · intro i hi
    have he := List.all_eq_true.mp hc.2 i (List.mem_range.mpr hi)
    rw [Bool.and_eq_true] at he
    have hr := fits_sound he.1 (ha.mul (qCos_holds _ _))
    rw [show wave (2*m) 1 i = 2 * (i : ℝ) / ((2*m : ℕ) : ℝ) * π by
      unfold wave angle; push_cast; ring]
    exact hr
  · intro i hi
    have he := List.all_eq_true.mp hc.2 i (List.mem_range.mpr hi)
    rw [Bool.and_eq_true] at he
    have hr := fits_sound he.2 (ha.mul (qSin_holds _ _))
    rw [show wave (2*m) 1 i = angle (2*m) (2*i) by unfold wave angle; push_cast; ring]
    exact hr

def signed (x : ℕ) (t : List ℤ) (i : ℕ) : ℤ := if x.testBit i then -t.getD i 0 else t.getD i 0

def radiusCol (m x : ℕ) (t : List ℤ) : ℤ := |total (signed x t) m| + m

variable {m : ℕ} [NeZero m] {f : ℝ → ℝ} {t : List ℤ}

theorem signed_close (he : entries m f t) (x : ℕ) {i : ℕ} (hi : i < m) :
    |(unit : ℝ) * (f (wave (2*m) 1 (↑(i : Fin (2*m)) : ℕ)) *
        field (word m x) (i : Fin (2*m))) - (signed x t i : ℝ)| ≤ 1 := by
  have hv : (i : Fin (2*m)).val = i := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : i < 2*m)]
  rw [field, word_low (by omega), hv, signed]
  have h := he i hi
  cases x.testBit i <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false, Int.cast_neg]
  · rw [mul_comm (f _), abs_sub_comm]
    exact h
  · rw [mul_neg, mul_comm (f _), mul_neg, neg_sub_neg]
    exact h

theorem wave_half_sign (hf : ∀ x : ℝ, f (x + π) = -f x) (i : Fin (2*m)) :
    f (wave (2*m) 1 (i + half m).val) = -f (wave (2*m) 1 i.val) := by
  have hw (j : ℤ) : wave (2*m) 1 (j + m) = wave (2*m) 1 j + π := by
    have hm := wave_half (NeZero.pos m) 1
    rw [Nat.cast_one, one_mul] at hm
    rw [← hm]
    simp [wave, mul_add]
  rw [val_add_half]
  split
  · rw [Nat.cast_add, hw, hf]
  · have hr := hw (↑(i.val - m : ℕ) : ℤ)
    rw [show (↑(i.val - m : ℕ) : ℤ) + m = i.val by omega] at hr
    rw [hr, hf, neg_neg]

theorem sum_col (he : entries m f t) (hf : ∀ x : ℝ, f (x + π) = -f x) (x : ℕ) :
    |(unit : ℝ) * ∑ i : Fin (2*m), f (wave (2*m) 1 i.val) * field (word m x) i| ≤
      2 * (radiusCol m x t : ℝ) := by
  have hsum := sum_half (fun i : Fin (2*m) => f (wave (2*m) 1 i.val) * field (word m x) i)
    (by intro i; rw [wave_half_sign hf, field_half (anti_word m x), neg_mul_neg])
  rw [hsum, mul_left_comm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [radiusCol, Int.cast_add, Int.cast_abs, total_eq, mul_sum]
  have ht (a b : ℝ) : |a| ≤ |a - b| + |b| := by simpa using abs_add_le (a - b) b
  refine (ht _ (∑ i ∈ range m, (signed x t i : ℝ))).trans ?_
  rw [← sum_sub_distrib, add_comm]
  refine add_le_add le_rfl ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (fun i hi => signed_close he x (mem_range.mp hi))).trans (by simp)

end Erdos1045.Box.Cert
