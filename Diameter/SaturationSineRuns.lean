module

public import Diameter.SaturationSineWalk

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Thrackle Fin.NatCast

variable {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}

def sign (o : ContactOrder G n) (r : Fin (2*n)) : ℂ := if stays o r then 1 else -1

namespace Runs

variable {o : ContactOrder G n} (b : Runs o)

theorem cut (j : ℕ) (hj : j ≤ b.h) : (b.J j : Fin (2*n)) ∈ o.boundaries := by
  rcases hj.eq_or_lt with h|h
  · have h₀ := (b.starts 0 (Nat.pos_of_ne_zero (NeZero.ne n))).mpr
      ⟨0,by have := b.h_min; omega,b.J_zero⟩
    rw [h,b.J_end,half_cast,← zero_add (Word.half n)]
    simpa only [ContactOrder.boundaries,mem_filter,mem_univ,true_and,o.source_half,
      o.target_half,Nat.cast_zero,and_comm] using h₀
  · exact (b.starts _ (b.J_lt_n h)).mpr ⟨j,h,rfl⟩

theorem interior (j k : ℕ) (hj : j < b.h) (hlo : b.J j < k) (hhi : k < b.J (j+1)) :
    (k : Fin (2*n)) ∉ o.boundaries := by
  intro h
  obtain ⟨i,hi,hi'⟩ := (b.starts k (hhi.trans_le (b.J_le_n hj))).mp h
  rcases le_or_gt i j with h|h
  · exact hlo.not_ge (hi' ▸ b.J_le h hj.le)
  · exact hhi.not_ge (hi' ▸ b.J_le h hi.le)

theorem within_block (j k : ℕ) (hj : j < b.h) (hlo : b.J j ≤ k) (hhi : k < b.J (j+1)) :
    sign o k = sign o (b.J j) ∧ center o k = center o (b.J j) := by
  induction k with
  | zero =>
    have e : b.J j = 0 := Nat.eq_zero_of_le_zero hlo
    rw [e]
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    rcases hlo.eq_or_lt with h|h
    · rw [h]
      exact ⟨rfl,rfl⟩
    have hn := b.interior j (k+1) hj h hhi
    rw [Nat.cast_add,Nat.cast_one] at hn
    obtain ⟨hs,hc,_⟩ := same_step o k hn
    obtain ⟨ht,hu⟩ := ih (by omega) (by omega)
    rw [Nat.cast_succ,hc]
    exact ⟨(show sign o (k+1) = sign o k by simp only [sign,hs]).trans ht,hu⟩

/-- The last step of a block exchanges the roles of the two endpoints. -/
theorem turn (j k : ℕ) (hj : j < b.h) (hk : b.J (j+1) = k+1) :
    moving o (b.J (j+1)) = center o (b.J j) ∧
    center o (b.J (j+1)) = moving o k + 1 ∧
    sign o (b.J (j+1)) = -sign o (b.J j) := by
  have hlt := b.J_step _ hj
  obtain ⟨hs,hc⟩ := b.within_block j k hj (by omega) (by omega)
  have hb := b.cut (j+1) hj
  rw [hk,Nat.cast_add,Nat.cast_one] at hb ⊢
  obtain ⟨ha,hd⟩ := switch_step o k hb
  refine ⟨ha.trans hc,hd,?_⟩
  rw [← hs]
  rw [boundary_iff] at hb
  by_cases h : stays o k <;> simp [sign,hb,h]

theorem following (j : ℕ) (hj : j < b.h) :
    moving o (b.J (j+1)) = center o (b.J j) ∧
    sign o (b.J (j+1)) = -sign o (b.J j) := by
  have hlt := b.J_step _ hj
  have ht := b.turn j (b.J (j+1) - 1) hj (by omega)
  exact ⟨ht.1,ht.2.2⟩

theorem sign_start (j : ℕ) (hj : j ≤ b.h) : sign o (b.J j) = (-1 : ℂ)^j := by
  induction j with
  | zero =>
    have hh : stays o 0 := b.first
    simp [b.J_zero,sign,hh]
  | succ j ih =>
    rw [(b.following j hj).2,ih (by omega),pow_succ,mul_neg_one]

theorem moving_end : moving o (b.J b.h) = moving o (b.J 0) := by
  rw [b.J_end,b.J_zero,Nat.cast_zero,half_cast,← zero_add (Word.half n),moving_half]

theorem center_end : center o (b.J b.h) = center o (b.J 0) := by
  rw [b.J_end,b.J_zero,Nat.cast_zero,half_cast,← zero_add (Word.half n),center_half]

theorem following_center (j : ℕ) (hj : j < b.h) :
    moving o (b.J ((j+2) % b.h)) = center o (b.J (j+1)) := by
  have hmin := b.h_min
  rcases lt_trichotomy (j+2) b.h with h|h|h
  · rw [Nat.mod_eq_of_lt h]
    exact (b.following (j+1) (by omega)).1
  · rw [h,Nat.mod_self,← b.moving_end,← h]
    exact (b.following (j+1) (by omega)).1
  · have he : j+1 = b.h := by omega
    rw [show j+2 = 1+b.h by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 1 < b.h),
      he,b.center_end]
    exact (b.following 0 (by omega)).1

theorem label_next (j k : ℕ) (hj : j < b.h) (hlo : b.J j ≤ k) (hhi : k < b.J (j+1)) :
    labels o (k : Fin n) + 1 =
      labels o (if k+1 < b.J (j+1) then ((k+1 : ℕ) : Fin n)
        else (b.J ((j+2) % b.h) : Fin n)) := by
  rw [labels_val o k (hhi.trans_le (b.J_le_n hj))]
  split
  next h =>
    have hn := b.interior j (k+1) hj (by omega) h
    rw [Nat.cast_add,Nat.cast_one] at hn
    rw [labels_val o _ (h.trans_le (b.J_le_n hj)),Nat.cast_add,Nat.cast_one]
    exact (same_step o _ hn).2.2.symm
  next h =>
    have hm := Nat.mod_lt (j+2) (show 0 < b.h by have := b.h_min; omega)
    rw [labels_val o _ (b.J_lt_n hm),b.following_center j hj]
    exact (b.turn j k hj (by omega)).2.1.symm

end Runs

end Erdos1045.Sine
