module

public import Diameter.GraphTelescoping

/-! # A chord of the force polygon crossing any given diagonal -/

@[expose] public section

namespace Erdos1045.ContactOrder

variable {n m : ℕ} [NeZero n] [NeZero m] {G : SimpleGraph (Fin n)}

/-- Without a common label on every antipodal pair, every half-turn of
consecutive sides contains a change of label. -/
theorem change_in_half {α : Type*} (f : Fin (2*m) → α)
    (h : ∀ x, ∃ r, f r ≠ x ∧ f (r + Word.half m) ≠ x) (a : Fin (2*m)) :
    ∃ i, 0 < (i-a).val ∧ (i-a).val < m ∧ f (i-1) ≠ f i := by
  by_contra hno
  have hconst : ∀ t : ℕ, ∀ r, (r-a).val = t → t < m → f r = f a := by
    intro t
    induction t with
    | zero =>
      intro r he _
      rw [show r = a from sub_eq_zero.mp (Fin.ext he)]
    | succ t ih =>
      intro r he ht
      have hv : (r-1-a).val = t := by
        have h' := Thrackle.val_step (x := r-1-a) (y := r-a) (by abel) (by omega)
        omega
      have hf : f (r-1) = f r := by
        by_contra hne
        exact hno ⟨r,by omega,by omega,hne⟩
      exact hf.symm.trans (ih (r-1) hv (by omega))
  obtain ⟨r,hr,hr'⟩ := h (f a)
  by_cases hlt : (r-a).val < m
  · exact hr (hconst _ _ rfl hlt)
  · apply hr' (hconst _ _ rfl ?_)
    rw [show r+Word.half m-a = r-a+Word.half m by abel, Word.val_add_half, ite_eq_right hlt]
    omega

variable (o : ContactOrder G m)

theorem change (r : Fin (2*m)) :
    o.source (r-1) ≠ o.source r ∨ o.target (r-1) ≠ o.target r := by
  by_contra h
  obtain ⟨hs,ht⟩ := not_or.mp h
  have he : r-1 = r := o.inj (Prod.ext (not_not.mp hs) (not_not.mp ht))
  have hv : (1 : Fin (2*m)).val = 1 :=
    (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by have := NeZero.ne m; omega))
  have h1 : (1 : Fin (2*m)) = 0 := by
    have h' : r-1 = r-0 := by rw [he,sub_zero]
    have ht : 1 + (r-1) = 1 + (r-0) := congrArg (1 + ·) h'
    rw [show (1 : Fin (2*m)) + (r-1) = r by abel, sub_zero] at ht
    exact add_right_cancel (ht.symm.trans (zero_add r).symm)
  rw [h1,Fin.val_zero] at hv
  contradiction

theorem source_change {r : Fin (2*m)} (h : o.source (r-1) ≠ o.source r) :
    o.siteStart (o.source r) = r := by
  by_contra hne
  have hx := (o.interval (o.source r) r).mp rfl
  have hy := Thrackle.val_step (x := r-1-o.siteStart (o.source r))
    (y := r-o.siteStart (o.source r)) (by abel) (Thrackle.offset_pos hne)
  exact h ((o.interval _ _).mpr (by omega))

theorem target_change {r : Fin (2*m)} (h : o.target (r-1) ≠ o.target r) :
    o.siteStart (o.target r) + Word.half m = r := by
  by_contra hne
  have hx := (o.target_interval (o.target r) r).mp rfl
  have hy := Thrackle.val_step (x := r-1-(o.siteStart (o.target r)+Word.half m))
    (y := r-(o.siteStart (o.target r)+Word.half m)) (by abel) (Thrackle.offset_pos hne)
  exact h ((o.target_interval _ _).mpr (by omega))

theorem change_long (hns : ∀ i, ∃ a b, G.Adj a b ∧ a ≠ i ∧ b ≠ i)
    (a b : Fin (2*m)) (hab : m ≤ (b-a).val) (hba : 1 < (a-b).val) :
    ∃ u v, (0 < (u-a).val ∧ (u-a).val < (b-a).val) ∧
      (0 < (v-b).val ∧ (v-b).val < (a-b).val) ∧
      ((o.source (u-1) ≠ o.source u ∧ o.source (v-1) ≠ o.source v) ∨
       (o.target (u-1) ≠ o.target u ∧ o.target (v-1) ≠ o.target v)) := by
  have hs : ∀ x, ∃ r, o.source r ≠ x ∧ o.source (r + Word.half m) ≠ x := by
    intro x
    obtain ⟨i,j,e,hi,hj⟩ := hns x
    obtain ⟨r,hr,hr'⟩ := o.complete i j e
    exact ⟨r,by rwa [hr], by rwa [o.source_half,hr']⟩
  have ht : ∀ x, ∃ r, o.target r ≠ x ∧ o.target (r + Word.half m) ≠ x := by
    intro x
    obtain ⟨r,hr,hr'⟩ := hs x
    rw [o.source_half] at hr'
    exact ⟨r,hr',by rwa [o.target_half]⟩
  have hv : (b+1-b).val = 1 := by
    rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rcases o.change (b+1) with h | h
  · obtain ⟨u,hu,hu',hc⟩ := change_in_half o.source hs a
    exact ⟨u,b+1,⟨hu,by omega⟩,⟨by omega,by omega⟩,.inl ⟨hc,h⟩⟩
  · obtain ⟨u,hu,hu',hc⟩ := change_in_half o.target ht a
    exact ⟨u,b+1,⟨hu,by omega⟩,⟨by omega,by omega⟩,.inr ⟨hc,h⟩⟩

/-- For each diagonal, some pair of source changes or some pair of
target changes strictly straddles its endpoints. -/
theorem crossing (hns : ∀ i, ∃ a b, G.Adj a b ∧ a ≠ i ∧ b ≠ i)
    (a b : Fin (2*m)) (hab : 1 < (b-a).val) (hba : 1 < (a-b).val) :
    ∃ u v, 0 < (u-a).val ∧ (u-a).val < (b-a).val ∧ (b-a).val < (v-a).val ∧
      ((o.source (u-1) ≠ o.source u ∧ o.source (v-1) ≠ o.source v) ∨
       (o.target (u-1) ≠ o.target u ∧ o.target (v-1) ≠ o.target v)) := by
  have hne : a ≠ b := by intro h; rw [h,sub_self,Fin.val_zero] at hab; omega
  have hrev := Thrackle.offset_rev hne
  have hout (v : Fin (2*m)) (h : 0 < (v-b).val ∧ (v-b).val < (a-b).val) :
      (b-a).val < (v-a).val := by
    rw [show v-a = (v-b)+(b-a) by abel, Fin.val_add_eq_of_add_lt (by omega)]
    omega
  by_cases hl : m ≤ (b-a).val
  · obtain ⟨u,v,hu,hv,hc⟩ := o.change_long hns a b hl hba
    exact ⟨u,v,hu.1,hu.2,hout _ hv,hc⟩
  · obtain ⟨v,u,hv,hu,hc⟩ := o.change_long hns b a (by omega) hab
    exact ⟨u,v,hu.1,hu.2,hout _ hv,hc.imp And.symm And.symm⟩

end Erdos1045.ContactOrder
