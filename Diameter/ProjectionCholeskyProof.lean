module

public import Diameter.ProjectionCholeskyState

/-!
# Diagonal margins from fixed-point Cholesky pivots
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Cholesky

open Finset Packed

variable {n k i j : ℕ} {C : Table}

theorem factor_zero (n : ℕ) (C : Table) (hi : i < k) : factor n C i k = 0 := by
  simp [factor, column, hi]

theorem factor_div (n : ℕ) (C : Table) (hi : j < i) :
    factor n C i j = residualAt C j (rows n C j) i / factor n C j j := by
  simp [factor, column, hi.not_gt, hi.ne']

theorem dot_eq (n : ℕ) (C : Table) (i : ℕ) (hj : j < k) :
    dotZ k (factor n C) i j =
      dotZ j (factor n C) i j + factor n C i j * factor n C j j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · rw [dotZ, sumZ, factor_zero n C h, mul_zero, add_zero]
      exact ih h
    · subst k
      rfl

theorem diagonal (hn : n ≤ 256) (h : test n C = true) (hi : i < n) :
    reserve ≤ C i i * unit - dotZ n (factor n C) i i := by
  have hd := (verified_column h hi).2.1
  rw [residual_eq hn h hi hi] at hd
  rw [dot_eq n C i hi, ← sub_sub]
  exact hd

theorem lower (hn : n ≤ 256) (h : test n C = true) (hi : i < n) (hj : j < i) :
    0 ≤ C i j * unit - dotZ n (factor n C) i j ∧
    C i j * unit - dotZ n (factor n C) i j ≤ unit := by
  have hk := hj.trans hi
  have hp := (verified_column h hk).1
  have hd := (le_abs_self _).trans ((verified_column h hk).2.2 j hk)
  rw [dot_eq n C i hk, factor_div n C hj, residual_eq hn h hk hi, ← sub_sub]
  let x := C i j * unit - dotZ j (factor n C) i j
  let d := factor n C j j
  change 0 ≤ x - x / d * d ∧ x - x / d * d ≤ unit
  have he : x - x / d * d = x % d := by
    rw [mul_comm, ← Int.emod_def]
  rw [he]
  exact ⟨Int.emod_nonneg x hp.ne', (Int.emod_lt_of_pos x hp).le.trans hd⟩

theorem dot_symm (n : ℕ) (Z : Table) (i j : ℕ) : dotZ n Z i j = dotZ n Z j i := by
  simp only [dotZ, sumZ_eq]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def cell (c : ℤ) : Bounds := ⟨(c-1) * unit, (c+1) * unit⟩

theorem cell_holds {c : ℤ} {x : ℝ} (h : |1000000000 * x + (c : ℝ)| ≤ 1) :
    (cell c).Holds (-((10000000000000 : ℤ) : ℝ)^2 * x) := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  unfold Bounds.Holds cell unit
  norm_num
  constructor <;> linarith only [hl,hu]

def boxes (n : ℕ) (C : Table) (i j : Fin n) := cell (C i.val j.val)
def witness (n : ℕ) (C : Table) (i j : Fin n) := factor n C i.val j.val

theorem gram_eq (n : ℕ) (C : Table) (i j : Fin n) :
    gram (witness n C) i j = dotZ n (factor n C) i.val j.val := by
  rw [dotZ, sumZ_eq]
  rfl

theorem off_bound (hn : n ≤ 256) (h : test n C = true) {i j : Fin n} (hj : j < i) :
    -2 * unit ≤ margin false (boxes n C i j) (gram (witness n C) i j) := by
  obtain ⟨ha,hb⟩ := lower hn h i.isLt (show j.val < i.val from hj)
  rw [gram_eq, margin, boxes, cell]
  simp only [Bool.false_eq_true, ↓reduceIte, le_min_iff]
  unfold unit at *
  constructor <;> linarith only [ha,hb]

theorem entry_margin (hn : n ≤ 256) (h : test n C = true) (i j : Fin n) :
    (if i = j then reserve - unit else -2 * unit) ≤
      margin (decide (i = j)) (mirror (boxes n C) i j) (gram (witness n C) i j) := by
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [ite_eq_right hij.ne, decide_eq_false hij.ne, mirror, ite_eq_right hij.not_ge,
      gram_symm]
    exact off_bound hn h hij
  · subst j
    have hd := diagonal hn h i.isLt
    simp only [↓reduceIte, decide_true, mirror, le_refl, margin, boxes, cell, gram_eq]
    unfold unit at *
    linarith only [hd]
  · rw [ite_eq_right hij.ne', decide_eq_false hij.ne', mirror, ite_eq_left hij.le]
    exact off_bound hn h hij

theorem passes (hn : n ≤ 256) (h : test n C = true) :
    Passes (witness n C) (mirror (boxes n C)) := by
  intro i
  apply lt_of_lt_of_le _ (sum_le_sum (s := univ) fun j _ => entry_margin hn h i j)
  have e (j : Fin n) : (if i = j then reserve - unit else -2 * unit) =
      (if i = j then reserve + unit else 0) + (-2 * unit) := by
    split <;> ring
  simp only [e, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold reserve unit
  omega

theorem verified (hn : n ≤ 256) (h : test n C = true) : VerifiedGrid n C := by
  intro A hs ha
  exact negDef_of_lower (b := 10000000000000) hs
    (fun i j hji => cell_holds (ha i j hji)) (passes hn h)

end Erdos1045.SecantMatrix.Cholesky
