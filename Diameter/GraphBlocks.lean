module

public import Diameter.GraphSteps
public import Diameter.GraphSums

/-!
# The block boundaries in a full contact ordering

An index is a block boundary exactly when its contact joins two core sites.
The number of these boundaries in a half-turn is the order of the core.
-/

@[expose] public section

namespace Erdos1045.ContactOrder

open Finset Thrackle

variable {n m : ℕ} [NeZero n] [NeZero m] {G : SimpleGraph (Fin n)}

theorem source_mem_core_iff (o : ContactOrder G m) (r : Fin (2*m)) :
    o.source r ∈ core G ↔ o.source (r-1) = o.source r ∨ o.source r = o.source (r+1) := by
  constructor
  · intro h
    by_contra hno
    obtain ⟨h₁,h₂⟩ := not_or.mp hno
    obtain ⟨y,g,hy⟩ := other_partner h (o.target r)
    obtain ⟨s,hs,hs'⟩ := o.complete _ _ g
    have hlt := (o.interval _ _).mp hs
    rw [o.source_change h₁,o.source_next h₂,add_sub_cancel_left,Fin.val_one',
      Nat.mod_eq_of_lt (by have := NeZero.ne m; omega)] at hlt
    have he : s = r := sub_eq_zero.mp (Fin.ext (show (s-r).val = 0 by omega))
    subst s
    exact hy hs'
  · have haux : ∀ s, o.source s = o.source r → s ≠ r → o.source r ∈ core G := by
      intro s hs hne
      have he : G.Adj (o.source r) (o.target s) := hs ▸ o.adj s
      have hneq : o.target s ≠ o.target r := fun h => hne (o.inj (Prod.ext hs h))
      exact mem_core.mpr (one_lt_card.mpr
        ⟨o.target s,mem_partners.mpr ⟨mem_univ _,he⟩,
         o.target r,mem_partners.mpr ⟨mem_univ _,o.adj r⟩,hneq⟩)
    have h1 : (1 : Fin (2*m)) ≠ 0 := by
      have hv : (1 : Fin (2*m)).val = 1 :=
        (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by have := NeZero.ne m; omega))
      intro h
      rw [h,Fin.val_zero] at hv
      contradiction
    rintro (h | h)
    · exact haux _ h (fun he => h1 (by
        have h' := congrArg (· + 1) he
        rw [sub_add_cancel] at h'
        exact add_left_cancel (h'.symm.trans (add_zero _).symm)))
    · exact haux _ h.symm (fun he => h1 (add_left_cancel (he.trans (add_zero _).symm)))

theorem target_mem_core_iff (o : ContactOrder G m) (r : Fin (2*m)) :
    o.target r ∈ core G ↔ o.target (r-1) = o.target r ∨ o.target r = o.target (r+1) := by
  rw [← o.source_half, o.source_mem_core_iff,
    show r+Word.half m-1 = r-1+Word.half m by abel,
    show r+Word.half m+1 = r+1+Word.half m by abel,
    o.source_half, o.source_half, o.source_half]

variable (o : ContactOrder G n)

/-- Both labels are nonleaves precisely where the fixed label switches. -/
theorem block_boundary (r : Fin (2*n)) :
    (o.source r ∈ core G ∧ o.target r ∈ core G) ↔
      ((o.source (r-1) = o.source r ∧ o.target r = o.target (r+1)) ∨
       (o.target (r-1) = o.target r ∧ o.source r = o.source (r+1))) := by
  rw [o.source_mem_core_iff, o.target_mem_core_iff]
  have h₁ := o.exclusive r
  have h₂ := o.exclusive (r+1)
  rw [add_sub_cancel_right] at h₂
  tauto

noncomputable def boundaries : Finset (Fin (2*n)) :=
  univ.filter fun r => o.source r ∈ core G ∧ o.target r ∈ core G

theorem boundaries_card (ht : Thrackle G) (hfull : (edgesUp G).card = n) :
    o.boundaries.card = 2 * (core G).card := by
  classical
  let f (i j : Fin n) : ℕ := if i ∈ core G then
    (if j ∈ core G ∧ G.Adj i j then 1 else 0) else 0
  have hf (i j : Fin n) (hij : ¬ G.Adj i j) : f i j = 0 := by simp [f,hij]
  have hr (i : Fin n) : ∑ j, f i j = if i ∈ core G then 2 else 0 := by
    by_cases hi : i ∈ core G
    · have h := ht.core_degree hfull hi
      simp only [f,ite_eq_left hi]
      rw [← h]
      simp [partners]
      apply congrArg Finset.card
      ext j
      simp
    · simp [f,hi]
  have he := o.sum_eq f hf
  simp_rw [hr] at he
  have h' : ∀ r, f (o.source r) (o.target r) =
      if o.source r ∈ core G ∧ o.target r ∈ core G then 1 else 0 := by
    intro r
    by_cases h : o.source r ∈ core G <;> simp [f,o.adj,h]
  simp_rw [h'] at he
  rw [← sum_filter, ← sum_filter] at he
  simpa [boundaries,mul_comm] using he

theorem half_boundaries_card (ht : Thrackle G) (hfull : (edgesUp G).card = n) :
    (o.boundaries.filter fun r => r.val < n).card = (core G).card := by
  have h : (o.boundaries.filter fun r => r.val < n).card =
      (o.boundaries.filter fun r => ¬ r.val < n).card := by
    refine card_bij (fun r _ => r+Word.half n) ?_ ?_ ?_
    · intro r hr
      obtain ⟨h,h'⟩ := mem_filter.mp hr
      have he := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [o.source_half,o.target_half]; exact he.symm⟩,
        by rw [Word.val_add_half,ite_eq_left h']; omega⟩
    · exact fun _ _ _ _ he => add_right_cancel he
    · intro r hr
      obtain ⟨h,h'⟩ := mem_filter.mp hr
      have he := (mem_filter.mp h).2
      exact ⟨r+Word.half n,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by
        rw [o.source_half,o.target_half]; exact he.symm⟩,
        by rw [Word.val_add_half,ite_eq_right h']; omega⟩,Word.add_half_twice _⟩
  have hc := card_filter_add_card_filter_not (s := o.boundaries) (fun r => r.val < n)
  have hb := o.boundaries_card ht hfull
  omega

end Erdos1045.ContactOrder
