module

public import Diameter.GraphMatching
public import Diameter.Word
import Diameter.BuildAfterGraphCycle

/-! # Encoding all contacts by an antiperiodic crossing word -/

@[expose] public section

namespace Erdos1045

open Word

variable {m : ℕ} [NeZero m] {G : SimpleGraph (Fin (2*m))}

/-- Opposite contacts rule out any contact shorter than the next offset. -/
theorem Thrackle.near_of_matched (ht : Thrackle G) (hm : 2 ≤ m)
    (hmatch : ∀ i, ∃ j, G.Adj i j ∧ (j-i).val = m)
    {i j : Fin (2*m)} (e : G.Adj i j) : m ≤ (j-i).val + 1 := by
  by_contra h
  let t : Fin (2*m) := ⟨m-1, by omega⟩
  let c := i + t
  have hc : (c-i).val = m-1 := by rw [show c-i = t by unfold c; abel]
  obtain ⟨d,f,hf⟩ := hmatch c
  have hd : (d-i).val = 2*m-1 := by
    rw [show d-i = d-c + (c-i) by abel, Fin.val_add_eq_ite, hc, hf]
    split <;> omega
  have h₁ : (i-i).val < (j-i).val := by simpa using Thrackle.offset_pos e.ne
  have h₂ : (j-i).val < (c-i).val := by omega
  have h₃ : (c-i).val < (d-i).val := by omega
  exact (ht.circular h₁ h₂ h₃).1 ⟨e,f⟩

theorem Thrackle.exists_anti_adj (ht : Thrackle G) (hfull : (edgesUp G).card = 2*m)
    (hm : 2 ≤ m) (hmatch : ∀ i, ∃ j, G.Adj i j ∧ (j-i).val = m) :
    ∃ s, Anti s ∧ ∀ i j, G.Adj i j ↔ Word.Adj s i j := by
  classical
  have hopp (i : Fin (2*m)) : G.Adj i (i + half m) := by
    obtain ⟨j,e,he⟩ := hmatch i
    have hji : j-i = half m := Fin.ext he
    rw [← hji, show i + (j-i) = j by abel]
    exact e
  let s := fun i : Fin (2*m) => if G.Adj (i+1) (i+half m) then true else false
  have hs (i : Fin (2*m)) : s i = true ↔ G.Adj (i+1) (i+half m) := by simp [s]
  have hs' (i : Fin (2*m)) : s i = false ↔ G.Adj i (i+half m+1) := by
    constructor
    · intro hi
      exact (ht.next_edge hfull (hopp i)).resolve_left (fun e => by
        have he := (hs i).mpr e
        rw [hi] at he
        contradiction)
    · intro e
      cases hi : s i
      · rfl
      · exact (ht.next_exclusive (hopp i) ⟨(hs i).mp hi,e⟩).elim
  refine ⟨s,?_,?_⟩
  · intro i
    cases hi : s i
    · apply (hs _).mpr
      rw [add_half_twice]
      exact ((hs' i).mp hi).symm
    · apply (hs' _).mpr
      rw [add_half_twice]
      exact ((hs i).mp hi).symm
  · intro i j
    have hshort : s (i-1) = true ↔ G.Adj i (i+half m-1) := by
      rw [hs, sub_add_cancel, show i-1+half m = i+half m-1 by abel]
    constructor
    · intro e
      have hlo := ht.near_of_matched hm hmatch e
      have hhi := ht.near_of_matched hm hmatch e.symm
      have hrev := Thrackle.offset_rev e.ne
      have hlong : (half m + 1).val = m + 1 :=
        Fin.val_add_one_of_lt' (by rw [val_half]; omega)
      have hbrief : (half m - 1).val + 1 = m :=
        (Thrackle.val_step (sub_add_cancel (half m) 1) (show 0 < (half m).val by
          rw [val_half]; omega)).symm
      have hcases : j-i = half m ∨ j-i = half m+1 ∨ j-i = half m-1 := by
        simp only [Fin.ext_iff, val_half]
        omega
      rcases hcases with h | h | h
      · exact Or.inl (by rw [← h]; abel)
      · have hj : j = i+half m+1 := by rw [add_assoc, ← h]; abel
        exact Or.inr (.inl ⟨(hs' i).mpr (hj ▸ e),hj⟩)
      · have hj : j = i+half m-1 := by rw [add_sub_assoc, ← h]; abel
        exact Or.inr (.inr ⟨hshort.mpr (hj ▸ e),hj⟩)
    · rintro (rfl | ⟨hi,rfl⟩ | ⟨hi,rfl⟩)
      · exact hopp i
      · exact (hs' i).mp hi
      · exact hshort.mp hi

theorem exists_anti_contacts {z : Fin (2*m) → ℂ} (ht : Thrackle (diameterGraph z))
    (hfull : (diameterEdges z).card = 2*m) (hm : 2 ≤ m)
    (hmatch : ∀ i, ∃ j, ‖z i - z j‖ = 2 ∧ (j-i).val = m) :
    ∃ s, Anti s ∧ Contacts s z :=
  ht.exists_anti_adj hfull hm hmatch

end Erdos1045
