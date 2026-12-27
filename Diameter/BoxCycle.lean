module

public import Diameter.Defs
public import Diameter.BoxWord
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Word
open scoped Fin.NatCast

variable {m : ℕ} [NeZero m]

theorem matrix_shift (i j t : Fin (2 * m)) :
    matrix (2 * m) (i + t) (j + t) = matrix (2 * m) i j := by
  have hm := NeZero.pos m
  unfold matrix
  congr 1
  rw [Fin.val_add_eq_ite, Fin.val_add_eq_ite]
  split_ifs
  · congr 1; omega
  · rw [← kernel_periodic hm ((↑(i.val + t.val - 2 * m) : ℤ) - ↑(j.val + t.val))]
    congr 1
    omega
  · rw [← kernel_periodic hm ((i.val : ℤ) - j.val)]
    congr 1
    omega
  · congr 1; omega

theorem V_shift (f : Fin (2 * m) → ℝ) (t : Fin (2 * m)) :
    V (fun i => f (i + t)) = V f := by
  unfold V energy
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun i => ?_
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun j => ?_
  simp only [Equiv.coe_addRight, matrix_shift]

theorem score_shift (s : Fin (2 * m) → Bool) (t : Fin (2 * m)) :
    score (fun i => s (i + t)) = score s :=
  V_shift (field s) t

theorem score_of_runs {s : Fin (2 * m) → Bool} {a b : ℕ} (hs : Runs s a b) :
    score s = score (triple m a b) := by
  obtain ⟨t, ht⟩ := hs
  rw [← score_shift s t, show (fun i => s (i + t)) = triple m a b from funext ht]

theorem score_of_balanced {s : Fin (2 * m) → Bool} (hs : Balanced s) :
    score s = score (canonical m) :=
  score_of_runs (a := width m) (b := m - 2 * width m) hs.to_canonical

theorem switch_shift (s : Fin (2 * m) → Bool) (i t : Fin (2 * m)) :
    switch (fun j => s (j + t)) i = fun j => switch s (i + t) (j + t) := by
  funext j
  simp only [switch, add_right_comm i t (half m), add_left_inj]

theorem sum_half (f : Fin (2 * m) → ℝ) (hf : ∀ i, f (i + half m) = f i) :
    ∑ i, f i = 2 * ∑ k ∈ Finset.range m, f (k : Fin (2 * m)) := by
  let g : ℕ → ℝ := fun k => f (k : Fin (2 * m))
  have ha : ∑ i, f i = ∑ k ∈ Finset.range (2 * m), g k := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : (i.val : Fin (2 * m)) = i :=
      Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt i.isLt])
    exact congrArg f he.symm
  rw [ha, show Finset.range (2 * m) = Finset.range (m + m) by rw [two_mul],
    Finset.sum_range_add, two_mul (∑ k ∈ Finset.range m, f (k : Fin (2 * m)))]
  apply congrArg ((∑ k ∈ Finset.range m, g k) + ·)
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have he : ((m + k : ℕ) : Fin (2 * m)) = (k : Fin (2 * m)) + half m := by
    apply Fin.ext
    rw [val_add_half, Fin.val_natCast, Fin.val_natCast,
      Nat.mod_eq_of_lt (show m + k < 2 * m by omega),
      Nat.mod_eq_of_lt (show k < 2 * m by omega)]
    split <;> omega
  dsimp only [g]
  rw [he, hf]

theorem n_mul_T (f : Fin (2 * m) → ℝ) (hf : ∀ i, f (i + half m) = -f i)
    (i : Fin (2 * m)) :
    ((2 * m : ℕ) : ℝ) * T f i = 4 *
      ∑ k ∈ Finset.range m, kernel (2 * m) ((i.val : ℤ) - k) * f (k : Fin (2 * m)) := by
  have hm := NeZero.pos m
  have h : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  rw [T, potential, sum_half _ (by
    intro j
    rw [matrix_half_right, hf, neg_mul_neg])]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  unfold matrix
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (show k < 2 * m by omega)]
  field_simp
  ring

theorem n_sq_mul_V (f : Fin (2 * m) → ℝ) (hf : ∀ i, f (i + half m) = -f i) :
    ((2 * m : ℕ) : ℝ) ^ 2 * V f =
      4 * ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
        kernel (2 * m) ((j : ℤ) - k) * f (j : Fin (2 * m)) * f (k : Fin (2 * m)) := by
  have hh : ∀ i, f (i + half m) * potential (matrix (2 * m)) f (i + half m) =
      f i * potential (matrix (2 * m)) f i := by
    intro i
    rw [hf, potential_half, neg_mul_neg]
  rw [V, ← pair_self, pair, sum_half _ hh, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h := n_mul_T f hf (j : Fin (2 * m))
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (show j < 2 * m by omega)] at h
  calc
    _ = f (j : Fin (2 * m)) * (((2 * m : ℕ) : ℝ) * T f (j : Fin (2 * m))) := by
      unfold T
      ring
    _ = _ := by
      rw [h]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring

end Erdos1045.Box
