module

public import Diameter.Defs
public import Diameter.IntervalPotentialGrid

@[expose] public section

namespace Erdos1045.Filters.Potential

open Finset Grid SecantMatrix
open scoped Fin.NatCast

variable {m : ℕ} [NeZero m] {t : Tables}

theorem sign_eq (x : ℕ) {i : ℕ} (hi : i < m) :
    (if word m x (i : Fin (2*m)) then (1:ℝ) else -1) = (bit x i : ℝ) := by
  have hv : (i : Fin (2*m)).val = i := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [word_low (hv.trans_lt hi), hv]
  unfold bit
  cases x.testBit i <;> norm_num

theorem field_eq (x : ℕ) {i : ℕ} (hi : i < m) :
    Box.field (word m x) (i : Fin (2*m)) = Box.amplitude (2*m) * (bit x i : ℝ) := by
  rw [← sign_eq x hi]
  unfold Box.field
  split <;> simp

theorem kernel_dist (m i j : ℕ) :
    Box.kernel (2*m) (Nat.dist j i) = Box.kernel (2*m) ((i:ℤ)-j) := by
  rcases le_total j i with h | h
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, ← neg_sub, Box.kernel_neg]

theorem exact_sum (x : ℕ) {i : ℕ} (hi : i < m) :
    scale m * Sample.potential (word m x) (i : Fin (2*m)) =
      (bit x i : ℝ) * ∑ j ∈ range m,
        ((bit x j : ℝ) * (1000000000000 * coefficient m (Nat.dist j i))) := by
  have ht := Box.n_mul_T _ (Box.field_half (anti_word m x)) (i : Fin (2*m))
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at ht
  rw [Sample.potential, sign_eq x hi]
  calc
    _ = (bit x i : ℝ) * (4000000000000 * Box.amplitude (2*m) *
        (((2*m:ℕ):ℝ) * Box.T (Box.field (word m x)) (i : Fin (2*m)))) := by
      unfold scale
      push_cast
      ring
    _ = _ := by
      rw [ht, ← mul_assoc (4000000000000 * Box.amplitude (2*m)) 4, mul_sum]
      apply congrArg ((bit x i : ℝ) * ·)
      apply sum_congr rfl
      intro j hj
      rw [field_eq x (mem_range.mp hj), coefficient, kernel_dist]
      ring

theorem close (h : valid m t) (hc : tablesCheck (2*m) (rate m) t = true)
    (x : ℕ) {i : ℕ} (hi : i < m) :
    |scale m * Sample.potential (word m x) (i : Fin (2*m)) - (value m t x i : ℝ)| ≤
      (m:ℝ) * 200 := by
  rw [exact_sum x hi, value_eq h x hi, Int.cast_mul, sumZ_eq,
    Fin.sum_univ_eq_sum_range (fun j => bit x j * weight m t (Nat.dist j i)), Int.cast_sum,
    ← mul_sub, abs_mul, ← Int.cast_abs, bit_abs, Int.cast_one, one_mul, ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he : (m:ℝ) * 200 = ∑ _j ∈ range m, (200:ℝ) := by simp
  rw [he]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  have he' := (h.good_at (i := Nat.dist j i) (by unfold Nat.dist; omega)).close (NeZero.pos m) hc
  rw [Int.cast_mul, ← mul_sub, abs_mul, ← Int.cast_abs, bit_abs, Int.cast_one, one_mul, abs_sub_comm]
  exact he'

theorem half (x : ℕ) (i : Fin (2*m)) :
    Sample.potential (word m x) (i + Word.half m) = Sample.potential (word m x) i := by
  unfold Sample.potential
  rw [anti_word m x i, Box.T_half]
  cases word m x i <;> simp

end Erdos1045.Filters.Potential
