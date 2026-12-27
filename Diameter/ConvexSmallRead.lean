module

public import Diameter.ConvexSmallTable
import Diameter.BuildAfterOddCellIntegral

@[expose] public section

namespace Erdos1045.Cone.SmallCaps

theorem sweep_get {f : ℕ → Bool} {m j : ℕ} (h : sweep f m) (h₁ : 0 < j) (h₂ : j ≤ m) :
    f j := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [sweep, Bool.and_eq_true] at h
    rcases h₂.eq_or_lt with he | hl
    · exact he.symm ▸ h.2
    exact ih h.1 (by omega)

theorem verified {n s k : ℕ} (hn : 16 ≤ n) (hn₁ : n ≤ 126) (he : Even n)
    (hs : 0 < s) (hb : 0 < b n s k) :
    Band.test n k (D n (s-1)) (U n (s-1)) (b n s k) (lam n s k) := by
  have hg : 0 < s ∧ s < steps n ∧ 0 < k ∧ k ≤ n/2 := by
    by_contra h
    simp only [b, ite_eq_right h, lt_self_iff_false] at hb
  have hv := table hn hn₁ he
  unfold orderTest at hv
  have hstep : sweep (check n s) (n/2) := sweep_get
    (f := fun j => sweep (check n j) (n/2)) (m := steps n - 1) (j := s)
    hv hs (Nat.le_sub_one_of_lt hg.2.1)
  have hc := sweep_get (f := check n s) (m := n/2) (j := k) hstep hg.2.2.1 hg.2.2.2
  simpa only [check, beq_eq_false_iff_ne.mpr hb.ne', Bool.false_or] using hc

end Erdos1045.Cone.SmallCaps

