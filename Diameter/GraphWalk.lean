module

public import Diameter.Graph
public import Mathlib.Tactic.Abel

/-!
# Cyclic order and the walk of contacts

Given a directed edge, the next endpoint sum is realized by advancing just
one endpoint. This is a combinatorial consequence of full edge count.
-/

@[expose] public section

namespace Erdos1045.Thrackle

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem eq_of_sum_eq (ht : Thrackle G) {a b c d : Fin n}
    (e : G.Adj a b) (f : G.Adj c d) (hs : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h : ∀ {i j k l : Fin n}, i < j → k < l → G.Adj i j → G.Adj k l →
      i + j = k + l → i = k ∧ j = l := by
    intro i j k l hij hkl e₀ f₀ hs₀
    have hp : (i,j) = (k,l) := ht.sum_injOn
      (mem_edgesUp.mpr ⟨hij, e₀⟩) (mem_edgesUp.mpr ⟨hkl, f₀⟩) hs₀
    exact Prod.mk.inj hp
  rcases lt_or_gt_of_ne e.ne with hab | hba <;> rcases lt_or_gt_of_ne f.ne with hcd | hdc
  · exact Or.inl (h hab hcd e f hs)
  · rw [add_comm c d] at hs
    exact Or.inr (h hab hdc e f.symm hs)
  · rw [add_comm a b] at hs
    exact Or.inr (h hba hcd e.symm f hs).symm
  · rw [add_comm a b, add_comm c d] at hs
    exact Or.inl (h hba hdc e.symm f.symm hs).symm

variable [NeZero n]

omit [NeZero n] in
theorem circular (ht : Thrackle G) {o a b c d : Fin n}
    (hab : (a-o).val < (b-o).val) (hbc : (b-o).val < (c-o).val)
    (hcd : (c-o).val < (d-o).val) :
    ¬ (G.Adj a b ∧ G.Adj c d) ∧ ¬ (G.Adj a d ∧ G.Adj b c) := by
  have h : (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
      (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c) := by
    have ha := Fin.coe_int_sub_eq_ite a o
    have hb := Fin.coe_int_sub_eq_ite b o
    have hc := Fin.coe_int_sub_eq_ite c o
    have hd := Fin.coe_int_sub_eq_ite d o
    split_ifs at ha hb hc hd <;> omega
  rcases h with ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩
  · exact ht u v w
  · exact ⟨fun p => (ht u v w).2 ⟨p.1.symm, p.2⟩, fun p => (ht u v w).1 ⟨p.2, p.1.symm⟩⟩
  · exact ⟨fun p => (ht u v w).1 ⟨p.2, p.1⟩, fun p => (ht u v w).2 ⟨p.2.symm, p.1.symm⟩⟩
  · exact ⟨fun p => (ht u v w).2 ⟨p.2.symm, p.1⟩, fun p => (ht u v w).1 ⟨p.1.symm, p.2⟩⟩

theorem offset_pos {a b : Fin n} (hne : a ≠ b) : 0 < (b-a).val :=
  Nat.pos_of_ne_zero fun h => hne (sub_eq_zero.mp (Fin.ext h : b-a = 0)).symm

omit [NeZero n] in
theorem offset_rev {a b : Fin n} (hne : a ≠ b) : (b-a).val + (a-b).val = n := by
  have h := Fin.coe_int_sub_eq_ite a b
  have h' := Fin.coe_int_sub_eq_ite b a
  split_ifs at h h' <;> omega

/-- Alternation expressed in coordinates with origin at the first endpoint. -/
theorem cross (ht : Thrackle G) {a b c d : Fin n}
    (e : G.Adj a b) (f : G.Adj c d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    ((c-a).val < (b-a).val ∧ (b-a).val < (d-a).val) ∨
    ((d-a).val < (b-a).val ∧ (b-a).val < (c-a).val) := by
  have hb : (a-a).val < (b-a).val := by simpa using offset_pos e.ne
  have hc : (a-a).val < (c-a).val := by simpa using offset_pos hac
  have hd : (a-a).val < (d-a).val := by simpa using offset_pos had
  have neq : ∀ {i j : Fin n}, i ≠ j → (i-a).val ≠ (j-a).val :=
    fun {i j} h q => h (by
      have he : i - a = j - a := Fin.ext q
      simpa using congrArg (· + a) he)
  rcases lt_or_gt_of_ne (neq f.ne) with h | h
  · have u : (c-a).val < (b-a).val :=
      (lt_or_gt_of_ne (neq hbc.symm)).resolve_right fun v => (ht.circular hb v h).1 ⟨e, f⟩
    have v : (b-a).val < (d-a).val :=
      (lt_or_gt_of_ne (neq hbd)).resolve_right fun w => (ht.circular hc h w).2 ⟨e, f⟩
    exact Or.inl ⟨u,v⟩
  · have u : (d-a).val < (b-a).val :=
      (lt_or_gt_of_ne (neq hbd.symm)).resolve_right fun v => (ht.circular hb v h).1 ⟨e, f.symm⟩
    have v : (b-a).val < (c-a).val :=
      (lt_or_gt_of_ne (neq hbc)).resolve_right fun w => (ht.circular hd h w).2 ⟨e, f.symm⟩
    exact Or.inr ⟨u,v⟩

/-- Consecutive sums correspond to adjacent cells of the endpoint walk. -/
theorem next_edge (ht : Thrackle G) (hfull : (edgesUp G).card = n)
    {a b : Fin n} (e : G.Adj a b) : G.Adj (a+1) b ∨ G.Adj a (b+1) := by
  obtain ⟨c,d,_,f,hs⟩ := ht.exists_sum hfull (a + b + 1)
  by_cases hac : a = c
  · subst c
    rw [add_assoc a] at hs
    exact Or.inr (add_left_cancel hs ▸ f)
  by_cases had : a = d
  · subst d
    rw [add_comm c, add_assoc a] at hs
    exact Or.inr (add_left_cancel hs ▸ f.symm)
  by_cases hbc : b = c
  · subst c
    rw [add_comm a b, add_assoc b] at hs
    exact Or.inl (add_left_cancel hs ▸ f.symm)
  by_cases hbd : b = d
  · subst d
    rw [add_comm c, add_comm a b, add_assoc b] at hs
    exact Or.inl (add_left_cancel hs ▸ f)
  have hor := ht.cross e f hac had hbc hbd
  have hx := offset_pos hac
  have hy := offset_pos had
  have hne := e.ne
  have h1 : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  have hs' : (c - a) + (d - a) = (b - a) + 1 := by
    rw [sub_add_sub_comm, hs]
    abel
  have hv := congrArg Fin.val hs'
  rw [Fin.val_add_eq_ite, Fin.val_add_eq_ite, h1] at hv
  exfalso
  split_ifs at hv <;> omega

theorem next_exclusive (ht : Thrackle G) {a b : Fin n} (e : G.Adj a b) :
    ¬ (G.Adj (a+1) b ∧ G.Adj a (b+1)) := by
  rintro ⟨f,g⟩
  rcases ht.eq_of_sum_eq f g (by abel) with h | h
  · have hne := e.ne
    have h1 : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
    have ho : (1 : Fin n) = 0 := add_left_cancel (h.1.trans (add_zero a).symm)
    rw [ho, Fin.val_zero] at h1
    exact Nat.zero_ne_one h1
  · exact e.ne h.2.symm

theorem val_step {x y : Fin n} (h : x + 1 = y) (hy : 0 < y.val) :
    y.val = x.val + 1 := by
  have h1 : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  have h' := congrArg Fin.val h
  rw [Fin.val_add_eq_ite, h1] at h'
  split_ifs at h' <;> omega

/-- Every offset between that of a contact and its reverse is attained. -/
theorem intermediate (ht : Thrackle G) (hfull : (edgesUp G).card = n)
    {a b : Fin n} (e : G.Adj a b) {L : ℕ} (hl : (b-a).val ≤ L) (hr : L ≤ (a-b).val) :
    ∃ i j, G.Adj i j ∧ (j-i).val = L := by
  by_contra h
  have avoid : ∀ {i j : Fin n}, G.Adj i j → (j-i).val ≠ L :=
    fun {i j} f hj => h ⟨i,j,f,hj⟩
  have hk := offset_pos e.ne
  have hwalk : ∀ t : ℕ, t ≤ n → ∃ i j, G.Adj i j ∧
      (i-a).val + (j-b).val = t ∧
      (j-i).val + (i-a).val = (b-a).val + (j-b).val ∧ (j-i).val < L := by
    intro t ht'
    induction t with
    | zero => exact ⟨a,b,e,by simp,by simp,lt_of_le_of_ne hl (avoid e)⟩
    | succ t ih =>
      obtain ⟨i,j,f,htot,hoff,hlo⟩ := ih (by omega)
      have hd := offset_pos f.ne
      rcases ht.next_edge hfull f with g | g
      · have hx : (i+1-a).val = (i-a).val + 1 := by
          rw [show i+1-a = (i-a)+1 by abel]
          exact Fin.val_add_one_of_lt' (by omega)
        have hd' := val_step (x := j-(i+1)) (y := j-i) (by abel) hd
        exact ⟨i+1,j,g,by omega,by omega,by omega⟩
      · have hy : (j+1-b).val = (j-b).val + 1 := by
          rw [show j+1-b = (j-b)+1 by abel]
          exact Fin.val_add_one_of_lt' (by omega)
        have hd' := val_step (x := j-i) (y := j+1-i) (by abel) (offset_pos g.ne)
        have havoid := avoid g
        exact ⟨i,j+1,g,by omega,by omega,by omega⟩
  obtain ⟨i,j,f,htot,_,hlo⟩ := hwalk n le_rfl
  have hs : i+j = a+b := by
    apply sub_eq_zero.mp
    rw [← sub_add_sub_comm]
    apply Fin.ext
    rw [Fin.val_add, htot, Nat.mod_self, Fin.val_zero]
  rcases ht.eq_of_sum_eq f e hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp at htot
    omega
  · exact hlo.not_ge hr

end Erdos1045.Thrackle
