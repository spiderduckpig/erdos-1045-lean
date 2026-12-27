module

public import Diameter.WordContacts
import Diameter.BuildAfterSmallEightFirstBound

/-!
# Exactness of the indexed list of contacts

The sum of endpoints, shifted by a half-turn, labels the matching
pairs by even residues and the crossings by odd residues. In particular
the list has no repetitions as unordered pairs.
-/

@[expose] public section

namespace Erdos1045.Word

variable {m : ℕ} [NeZero m] {s t : Fin (2 * m) → Bool}
  {z : Fin (2 * m) → ℂ} {i j k l : Fin (2 * m)}

/-- The pair `i,j` occurs at index `k` in either orientation. -/
def EdgeAt (s : Fin (2 * m) → Bool) (k i j : Fin (2 * m)) : Prop :=
  endpoints s k = (i, j) ∨ endpoints s k = (j, i)

theorem crossing_add_half (hs : Anti s) (i : Fin (2 * m)) :
    crossing s (i + half m) = (crossing s i).swap := by
  cases hi : s i <;> simp [crossing, hs i, hi]

theorem adj_crossing (s : Fin (2 * m) → Bool) (i : Fin (2 * m)) :
    Adj s (crossing s i).1 (crossing s i).2 := by
  cases hi : s i
  · simp [Adj, crossing, hi]
  · simp only [crossing, hi, ite_true]
    right; right
    exact ⟨by simpa using hi, by abel⟩

theorem adj_endpoints (s : Fin (2 * m) → Bool) (i : Fin (2 * m)) :
    Adj s (endpoints s i).1 (endpoints s i).2 := by
  unfold endpoints
  split
  · exact .inl rfl
  · exact adj_crossing _ _

theorem EdgeAt.adj (h : EdgeAt s k i j) (hs : Anti s) : Adj s i j := by
  have ha := adj_endpoints s k
  rcases h with h | h <;> rw [h] at ha
  · exact ha
  · exact ha.symm hs

theorem exists_matching (s : Fin (2 * m) → Bool) (i : Fin (2 * m)) :
    ∃ k, EdgeAt s k i (i + half m) := by
  by_cases hi : i.val < m
  · exact ⟨i, .inl (by simp [endpoints, hi])⟩
  have hj : (i + half m).val < m := by rw [val_add_half, ite_eq_right hi]; omega
  exact ⟨i + half m, .inr (by simp [endpoints, hj])⟩

theorem exists_crossing (hs : Anti s) (i : Fin (2 * m)) :
    ∃ k, EdgeAt s k (crossing s i).1 (crossing s i).2 := by
  by_cases hi : i.val < m
  · have hj : ¬ (i + half m).val < m := by rw [val_add_half, ite_eq_left hi]; omega
    exact ⟨i + half m, .inl (by simp [endpoints, hj])⟩
  exact ⟨i, .inr (by simp [endpoints, hi, crossing_add_half hs]; rfl)⟩

theorem adj_iff_edgeAt (hs : Anti s) (i j : Fin (2 * m)) :
    Adj s i j ↔ ∃ k, EdgeAt s k i j := by
  constructor
  · rintro (rfl | ⟨hi, rfl⟩ | ⟨hi, rfl⟩)
    · exact exists_matching s i
    · simpa only [crossing, hi, Bool.false_eq_true, ite_false] using exists_crossing hs i
    · have h := exists_crossing hs (i - 1)
      simpa only [crossing, hi, ite_true, sub_add_cancel,
        show i - 1 + half m = i + half m - 1 by abel] using h
  · rintro ⟨k, hk⟩
    exact hk.adj hs

theorem endpoint_code (s : Fin (2 * m) → Bool) (i : Fin (2 * m)) :
    ((endpoints s i).1 + (endpoints s i).2 + half m).val =
      if i.val < m then 2 * i.val else 2 * (i.val - m) + 1 := by
  have hm := NeZero.ne m
  unfold endpoints
  split
  · rename_i hi
    change (i + (i + half m) + half m).val = _
    rw [← add_assoc i, add_half_twice, Fin.val_add_eq_of_add_lt (by omega)]
    omega
  · rename_i hi
    let j := i + half m
    have hj : j.val = i.val - m := by rw [show j = i + half m by rfl, val_add_half, ite_eq_right hi]
    have he : (crossing s j).1 + (crossing s j).2 + half m = j + j + 1 := by
      cases h : s j <;> simp only [crossing, h, ite_true, Bool.false_eq_true, ite_false]
      · rw [← add_assoc j (j + half m), add_right_comm _ (1 : Fin (2 * m)),
          ← add_assoc j j, add_half_twice]
      · rw [← add_assoc (j + 1) j, add_half_twice, add_right_comm]
    rw [he, Fin.val_add_eq_ite, Fin.val_add_eq_of_add_lt (by omega : j.val + j.val < 2 * m),
      Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
    split <;> omega

theorem EdgeAt.code (h : EdgeAt s k i j) :
    (i + j + half m).val = if k.val < m then 2 * k.val else 2 * (k.val - m) + 1 := by
  have he := endpoint_code s k
  rcases h with h | h <;> rw [h] at he
  · exact he
  · rw [add_comm i j]
    exact he

theorem EdgeAt.unique (hk : EdgeAt s k i j) (hl : EdgeAt t l i j) : k = l := by
  have he := hk.code.symm.trans hl.code
  apply Fin.ext
  split_ifs at he <;> omega

theorem adj_iff_unique_edgeAt (hs : Anti s) (i j : Fin (2 * m)) :
    Adj s i j ↔ ∃! k, EdgeAt s k i j := by
  rw [adj_iff_edgeAt hs]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, hk, fun _ hl => hl.unique hk⟩, ExistsUnique.exists⟩

theorem contacts_iff_unique (hs : Anti s) :
    Contacts s z ↔ ∀ i j, ‖z i - z j‖ = 2 ↔ ∃! k, EdgeAt s k i j := by
  simp only [Contacts, adj_iff_unique_edgeAt hs]

/-- The contact graph determines each sign when the order is at least four. -/
theorem adj_next_iff (hm : 2 ≤ m) (s : Fin (2 * m) → Bool) (i : Fin (2 * m)) :
    Adj s i (i + half m + 1) ↔ s i = false := by
  have h₁ : (1 : Fin (2 * m)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hne : (1 : Fin (2 * m)) ≠ 0 := by
    intro h
    rw [h, Fin.val_zero] at h₁
    contradiction
  have h₂ : (1 : Fin (2 * m)) + 1 ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_add_eq_of_add_lt (by omega), Fin.val_zero] at this
    omega
  constructor
  · rintro (h | ⟨hf, _⟩ | ⟨_, h⟩)
    · exact (hne (add_eq_left.mp h)).elim
    · exact hf
    · have he := eq_sub_iff_add_eq.mp h
      rw [add_assoc] at he
      exact (h₂ (add_eq_left.mp he)).elim
  · exact fun hf => .inr (.inl ⟨hf, rfl⟩)

theorem Contacts.unique (hm : 2 ≤ m) (hs : Contacts s z) (ht : Contacts t z) : s = t := by
  funext i
  have he := (adj_next_iff hm s i).symm.trans
    ((hs _ _).symm.trans ((ht _ _).trans (adj_next_iff hm t i)))
  cases hi : s i <;> cases hj : t i <;> simp_all

end Erdos1045.Word
