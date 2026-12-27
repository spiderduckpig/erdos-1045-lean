module

public import Diameter.ProjectionCholesky

/-!
# Exact interpretation of the packed Gram rows
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Cholesky

open Packed

variable {n k i j : ℕ} {C : Table}

theorem verified_column (h : test n C = true) (hk : k < n) :
    0 < factor n C k k ∧
    reserve ≤ residualAt C k (rows n C k) k - factor n C k k * factor n C k k ∧
    ∀ i < n, |factor n C i k| ≤ unit := by
  have he := allRows_sound h k hk
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨hp,hs⟩,hb⟩ := he
  have hd : factor n C k k = pivot (residualAt C k (rows n C k) k) := by
    simp [factor, column]
  rw [hd]
  refine ⟨hp,hs,fun i hi => ?_⟩
  have h' := of_decide_eq_true (allRows_sound hb i hi)
  unfold factor unit
  rw [abs_le]
  omega

theorem rows_eq (n : ℕ) (C : Table) (k i : ℕ) :
    rows n C k i = encode base n (fun j => bias + dotZ k (factor n C) i j) := by
  induction k with
  | zero => simp [rows, zeroGram, dotZ, sumZ]
  | succ k ih =>
    change rows n C k i + factor n C i k * encode base n (fun j => factor n C j k) = _
    rw [ih, ← encode_mul, ← encode_add]
    simp only [dotZ, sumZ, add_assoc]

theorem read_eq (hn : n ≤ 256) (h : test n C = true) (hk : k ≤ n) (hi : i < n) (hj : j < n) :
    read base (rows n C k i) j - bias = dotZ k (factor n C) i j := by
  have hd (l : ℕ) (hl : l < n) :
      |dotZ k (factor n C) i l| ≤ (k:ℤ) * (unit * unit) :=
    entry_bound (A := factor n C) (B := fun a b => factor n C b a)
      (fun _ ht => (verified_column h (ht.trans_le hk)).2.2 i hi)
      (fun _ ht => (verified_column h (ht.trans_le hk)).2.2) hl
  rw [rows_eq, read_encode (by decide : 0 < base) _ j hj, add_sub_cancel_left]
  intro l hl
  have hl' := abs_le.mp (hd l hl)
  unfold unit at hl'
  unfold base bias
  omega

theorem residual_eq (hn : n ≤ 256) (h : test n C = true) (hk : k < n) (hi : i < n) :
    residualAt C k (rows n C k) i = C i k * unit - dotZ k (factor n C) i k := by
  rw [residualAt, read_eq hn h hk.le hi hk]

end Erdos1045.SecantMatrix.Cholesky
