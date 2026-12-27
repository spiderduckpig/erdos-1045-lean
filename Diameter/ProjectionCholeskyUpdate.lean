module

public import Diameter.ProjectionCholeskyColumn

/-!
# Correctness of the unsigned update
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Cholesky.Quick

open Packed

variable {n k i j : ℕ} {C : Table}

theorem Synced.next (hs : Synced n C k) (hp : Prefix n C k) (g : GoodStep n C k)
    (hn : n ≤ 256) (hk : k < n) : Synced n C (k+1) := by
  have hp' := g.extend hs hp hn hk
  intro i hil hi
  let f (t : ℕ) := bias + dotZ (k+1) (factor n C) i (k+1+t)
  have hz : 0 ≤ encode base (n-(k+1)) f := by
    rw [encode_eq]
    apply Finset.sum_nonneg
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hd := hp'.digit hn hk hi (show k+1+j < n by omega)
    exact mul_nonneg ((by decide : (0:ℤ) ≤ unit*unit).trans hd.1)
      (pow_nonneg (by decide : (0:ℤ) ≤ base) _)
  rw [rows]
  refine advance_eq hz ?_
  rw [(hs.split hp hn (by omega) hi).2, g.offdiag hs hp hn hil hi, U_eq,
    add_sub_cancel_right, pack_eq, scale_ones, U_eq, ← encode_sub, ← encode_mul, ← encode_add]
  rw [encode_eq,encode_eq]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h' := Finset.mem_range.mp hj
  rw [g.offdiag hs hp hn (by omega : k < k+1+j) (by omega), add_sub_cancel_right]
  simp only [dotZ, sumZ, add_assoc]

theorem regular (hn : n ≤ 256) (h : test n C = true) : Cholesky.test n C = true := by
  have hs (k : ℕ) (hk : k ≤ n) : Prefix n C k ∧ Synced n C k := by
    induction k with
    | zero => exact ⟨fun t ht => by omega, synced_zero n C⟩
    | succ k ih =>
      obtain ⟨hp,hs⟩ := ih (by omega)
      have hg := of_good (allRows_sound h k hk)
      exact ⟨hg.extend hs hp hn hk, hs.next hp hg hn hk⟩
  exact Packed.allRows_iff.mpr (hs n le_rfl).1

end Erdos1045.SecantMatrix.Cholesky.Quick
