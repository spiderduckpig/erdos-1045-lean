module

public import Diameter.GraphWalk

/-! # Opposite contacts and the cut at a shortest forward offset -/

@[expose] public section

namespace Erdos1045.Thrackle

variable {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}

theorem cut_of_min (ht : Thrackle G) {a b : Fin n} (e : G.Adj a b)
    (hmin : ∀ i j, G.Adj i j → (b-a).val ≤ (j-i).val)
    (i j : Fin n) (f : G.Adj i j) (hab : (i,j) ≠ (a,b)) (hba : (i,j) ≠ (b,a)) :
    (i-a).val ≤ (b-a).val ↔ (b-a).val < (j-a).val := by
  have hright : ∀ {x y : Fin n}, G.Adj x y → (x,y) ≠ (a,b) → (x,y) ≠ (b,a) →
      (a = x ∨ b = x) → (b-a).val < (y-a).val := by
    intro x y g h₁ h₂ h
    rcases h with rfl | rfl
    · refine lt_of_le_of_ne (hmin _ _ g) fun he => h₁ ?_
      have h' : b-a = y-a := Fin.ext he
      have : b = y := by simpa using congrArg (· + a) h'
      exact Prod.ext rfl this.symm
    · have hp := offset_pos (show a ≠ y from fun he => h₂ (Prod.ext rfl he.symm))
      have hq := hmin _ _ g.symm
      have he := Fin.coe_int_sub_eq_ite (b-a) (y-a)
      rw [show b-a-(y-a) = b-y by abel] at he
      split_ifs at he <;> omega
  have hleft : ∀ {x : Fin n}, (a = x ∨ b = x) → (x-a).val ≤ (b-a).val := by
    rintro _ (rfl | rfl) <;> simp
  by_cases hi : a = i ∨ b = i
  · exact iff_of_true (hleft hi) (hright f hab hba hi)
  by_cases hj : a = j ∨ b = j
  · have ho := hright f.symm (fun h => hba (congrArg Prod.swap h))
      (fun h => hab (congrArg Prod.swap h)) hj
    exact iff_of_false ho.not_ge (hleft hj).not_gt
  have hc := ht.cross e f (fun h => hi (.inl h)) (fun h => hj (.inl h))
    (fun h => hi (.inr h)) (fun h => hj (.inr h))
  omega

variable {m : ℕ} [NeZero m] {H : SimpleGraph (Fin (2*m))}

/-- An edge in the central three offsets with a prescribed opposite sum
is forced to be the corresponding opposite edge. -/
theorem matched_of_near (ht : Thrackle H) (hfull : (edgesUp H).card = 2*m)
    (hne : ∀ i j, H.Adj i j → m ≤ (j-i).val + 1) (i : Fin (2*m)) :
    ∃ j, H.Adj i j ∧ (j-i).val = m := by
  let k : Fin (2*m) := ⟨m, by have := NeZero.ne m; omega⟩
  obtain ⟨a,b,_,e,hs⟩ := ht.exists_sum hfull (i+i+k)
  have h₁ := hne a b e
  have h₂ := hne b a e.symm
  have hr := offset_rev e.ne
  have hs' : (a-i) + (b-i) = k := by rw [sub_add_sub_comm, hs]; abel
  have hv := congrArg Fin.val hs'
  rw [Fin.val_add_eq_ite] at hv
  change (if 2*m ≤ (a-i).val + (b-i).val then (a-i).val + (b-i).val - 2*m
    else (a-i).val + (b-i).val) = m at hv
  have hd := Fin.coe_int_sub_eq_ite (b-i) (a-i)
  rw [show b-i-(a-i) = b-a by abel] at hd
  have hc : ((a-i).val = 0 ∧ (b-i).val = m) ∨ ((b-i).val = 0 ∧ (a-i).val = m) := by
    split_ifs at hv hd <;> omega
  rcases hc with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · have hai : a = i := sub_eq_zero.mp (Fin.ext ha)
    exact ⟨b, hai ▸ e, hb⟩
  · have hbi : b = i := sub_eq_zero.mp (Fin.ext hb)
    exact ⟨a, hbi ▸ e.symm, ha⟩

theorem exists_short_min (ht : Thrackle H) (hfull : (edgesUp H).card = 2*m)
    (hmiss : ¬ ∀ i, ∃ j, H.Adj i j ∧ (j-i).val = m) :
    ∃ a b, H.Adj a b ∧ (b-a).val + 2 ≤ m ∧
      ∀ i j, H.Adj i j → (b-a).val ≤ (j-i).val := by
  classical
  let P (t : ℕ) := ∃ i j, H.Adj i j ∧ (j-i).val = t
  have hP : ∃ t, P t := by
    obtain ⟨a,b,_,e,_⟩ := ht.exists_sum hfull 0
    exact ⟨_, a,b,e,rfl⟩
  obtain ⟨a,b,e,he⟩ := Nat.find_spec hP
  have hmin : ∀ i j, H.Adj i j → (b-a).val ≤ (j-i).val :=
    fun i j f => he ▸ Nat.find_min' hP ⟨i,j,f,rfl⟩
  refine ⟨a,b,e,?_,hmin⟩
  by_contra h
  exact hmiss (ht.matched_of_near hfull (fun i j f => by have := hmin i j f; omega))

/-- Failure of the perfect opposite matching forces a cut with a single
exceptional contact, whose endpoints both have the positive sign. -/
theorem exists_short_cut (ht : Thrackle H) (hfull : (edgesUp H).card = 2*m)
    (_hm : 2 ≤ m) (hmiss : ¬ ∀ i, ∃ j, H.Adj i j ∧ (j-i).val = m) :
    ∃ a b, H.Adj a b ∧ (b-a).val + 2 ≤ m ∧
      ∀ i j, H.Adj i j → (i,j) ≠ (a,b) → (i,j) ≠ (b,a) →
        ((i-a).val ≤ (b-a).val ↔ (b-a).val < (j-a).val) := by
  obtain ⟨a,b,e,h,hmin⟩ := ht.exists_short_min hfull hmiss
  exact ⟨a,b,e,h,ht.cut_of_min e hmin⟩

/-- The exact two-step obstruction used by the geometric deficit bound. -/
theorem exists_long_of_not_matched (ht : Thrackle H) (hfull : (edgesUp H).card = 2*m)
    (_hm : 2 ≤ m) (hmiss : ¬ ∀ i, ∃ j, H.Adj i j ∧ (j-i).val = m) :
    ∃ i j, H.Adj i j ∧ (j-i).val = m + 2 := by
  obtain ⟨a,b,e,h,_⟩ := ht.exists_short_min hfull hmiss
  have hr := offset_rev e.ne
  exact ht.intermediate hfull e (by omega) (by omega)

end Erdos1045.Thrackle
