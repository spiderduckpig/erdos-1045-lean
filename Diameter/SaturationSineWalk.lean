module

public import Diameter.SaturationBlocks
import Diameter.BuildAfterFrozenSolved

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Thrackle Fin.NatCast

variable {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} (o : ContactOrder G n)

/-- At a contact, the next transition either holds the source fixed or
holds the target fixed. -/
def stays (r : Fin (2*n)) : Prop := o.source r = o.source (r+1)

instance (r : Fin (2*n)) : Decidable (stays o r) :=
  inferInstanceAs (Decidable (o.source r = o.source (r+1)))

def moving (r : Fin (2*n)) : Fin n := if stays o r then o.target r else o.source r

def center (r : Fin (2*n)) : Fin n := if stays o r then o.source r else o.target r

theorem target_stays (r : Fin (2*n)) : o.target r = o.target (r+1) ↔ ¬ stays o r := by
  simpa only [add_sub_cancel_right,stays] using (o.exclusive (r+1)).symm

theorem stays_half (r : Fin (2*n)) : stays o (r + Word.half n) ↔ ¬ stays o r := by
  unfold stays
  rw [add_right_comm,o.source_half,o.source_half]
  exact target_stays o r

theorem moving_half (r : Fin (2*n)) : moving o (r + Word.half n) = moving o r := by
  simp only [moving,stays_half,o.source_half,o.target_half,ite_not]

theorem center_half (r : Fin (2*n)) : center o (r + Word.half n) = center o r := by
  simp only [center,stays_half,o.source_half,o.target_half,ite_not]

theorem boundary_iff (r : Fin (2*n)) :
    r+1 ∈ o.boundaries ↔ (stays o (r+1) ↔ ¬ stays o r) := by
  simp only [ContactOrder.boundaries,mem_filter,mem_univ,true_and,o.block_boundary,
    add_sub_cancel_right,target_stays]
  unfold stays
  tauto

theorem center_core (r : Fin (2*n)) : center o r ∈ core G := by
  by_cases h : stays o r
  · rw [center,ite_eq_left h,o.source_mem_core_iff]
    exact .inr h
  · rw [center,ite_eq_right h,o.target_mem_core_iff]
    exact .inr ((target_stays o r).mpr h)

theorem moving_core (r : Fin (2*n)) : moving o r ∈ core G ↔ r ∈ o.boundaries := by
  have hc := center_core o r
  simp only [ContactOrder.boundaries,mem_filter,mem_univ,true_and]
  by_cases h : stays o r <;> simp [moving,center,h] at hc ⊢ <;> simp [hc]

theorem moving_adj (r : Fin (2*n)) : G.Adj (moving o r) (center o r) := by
  by_cases h : stays o r
  · simpa only [moving,center,ite_eq_left h] using (o.adj r).symm
  · simpa only [moving,center,ite_eq_right h] using o.adj r

theorem same_step (r : Fin (2*n)) (h : r+1 ∉ o.boundaries) :
    (stays o (r+1) ↔ stays o r) ∧
      center o (r+1) = center o r ∧ moving o (r+1) = moving o r + 1 := by
  rw [boundary_iff] at h
  have he : stays o (r+1) ↔ stays o r := by tauto
  refine ⟨he,?_⟩
  by_cases hd : stays o r
  · have ht : o.target r ≠ o.target (r+1) := fun e => (target_stays o r).mp e hd
    simp only [center,moving,ite_eq_left hd,ite_eq_left (he.mpr hd)]
    exact ⟨Eq.symm hd,o.target_step ht⟩
  · simp only [center,moving,ite_eq_right hd,ite_eq_right (he.not.mpr hd)]
    exact ⟨((target_stays o r).mpr hd).symm,o.source_step hd⟩

theorem switch_step (r : Fin (2*n)) (h : r+1 ∈ o.boundaries) :
    moving o (r+1) = center o r ∧ center o (r+1) = moving o r + 1 := by
  rw [boundary_iff] at h
  by_cases hd : stays o r
  · have ht : o.target r ≠ o.target (r+1) := fun e => (target_stays o r).mp e hd
    have hn : ¬ stays o (r+1) := fun e => h.mp e hd
    simp only [center,moving,ite_eq_left hd,ite_eq_right hn]
    exact ⟨Eq.symm hd,o.target_step ht⟩
  · simp only [center,moving,ite_eq_right hd,ite_eq_left (h.mpr hd)]
    exact ⟨((target_stays o r).mpr hd).symm,o.source_step hd⟩

theorem start_next (r : Fin (2*n)) :
    o.siteStart (moving o r + 1) = r+1 ∨ o.siteStart (moving o r + 1) = r+1+Word.half n := by
  by_cases h : stays o r
  · right
    rw [moving,ite_eq_left h,← o.source_half,add_right_comm]
    exact o.source_next (fun he => (stays_half o r).mp he h)
  · left
    rw [moving,ite_eq_right h]
    exact o.source_next h

theorem moving_eq (r s : Fin (2*n)) (he : moving o r = moving o s) :
    r = s ∨ r = s + Word.half n := by
  have h := start_next o r
  rw [he] at h
  rcases h with h|h <;> rcases start_next o s with k|k
  · exact .inl (add_right_cancel (h.symm.trans k))
  · rw [add_right_comm] at k
    exact .inr (add_right_cancel (h.symm.trans k))
  · rw [add_right_comm] at h
    have e : r + Word.half n = s := add_right_cancel (h.symm.trans k)
    exact .inr (by rw [← e,Word.add_half_twice])
  · exact .inl (add_right_cancel (add_right_cancel (h.symm.trans k)))

/-- A half-turn contains every departing vertex exactly once. -/
theorem moving_injective :
    Function.Injective (fun k : Fin n => moving o (k.val : Fin (2*n))) := by
  intro i j he
  have hi := slot_val i.isLt.le
  have hj := slot_val j.isLt.le
  rcases moving_eq o _ _ he with h | h
  · exact Fin.ext (hi.symm.trans ((congrArg Fin.val h).trans hj))
  · rw [h,Word.val_add_half,hj,ite_eq_left j.isLt] at hi
    omega

def labels : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun k : Fin n => moving o (k.val : Fin (2*n)))
    (Finite.injective_iff_bijective.mp (moving_injective o))

theorem labels_val (k : ℕ) (hk : k < n) :
    labels o (k : Fin n) = moving o (k : Fin (2*n)) := by
  change moving o (↑(k : Fin n).val) = _
  rw [Fin.val_natCast,Nat.mod_eq_of_lt hk]

end Erdos1045.Sine
