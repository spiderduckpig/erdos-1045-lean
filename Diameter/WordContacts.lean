module

public import Diameter.WordClass
import Diameter.BuildGroup0011

/-!
# The contacts of an antiperiodic word

Orient a matching edge from its positive endpoint, and each crossing
from its negative slot. Every vertex then has exactly one outgoing edge.
-/

@[expose] public section

namespace Erdos1045.Word

variable {m : ℕ} [NeZero m] {s u : Fin (2 * m) → Bool}
  {z : Fin (2 * m) → ℂ} {i j : Fin (2 * m)}

/-- The successor in the orientation of the contact graph. -/
def succ (s : Fin (2 * m) → Bool) (i : Fin (2 * m)) : Fin (2 * m) :=
  if s i then i + half m else i + half m + 1

theorem adj_iff_succ (hs : Anti s) (i j : Fin (2 * m)) :
    Adj s i j ↔ succ s i = j ∨ succ s j = i := by
  constructor
  · rintro (rfl | ⟨hi, rfl⟩ | ⟨hi, rfl⟩)
    · cases hi : s i <;> simp [succ, hs i, hi]
    · left
      simp [succ, hi]
    · right
      rw [show i + half m - 1 = i - 1 + half m by abel]
      simp [succ, hs (i - 1), hi]
  · rintro (h | h)
    · subst j
      cases hi : s i <;> simp [Adj, succ, hi]
    · subst i
      cases hj : s j
      · right; right
        simp [succ, hj, hs j, show j + half m + 1 + half m = j + 1 by
          rw [add_right_comm, add_half_twice]]
      · left
        simp [succ, hj]

theorem Adj.symm (hs : Anti s) (h : Adj s i j) : Adj s j i := by
  rw [adj_iff_succ hs] at h ⊢
  exact h.symm

theorem Adj.shift (t : Fin (2 * m)) :
    Adj (fun k => s (k + t)) i j ↔ Adj s (i + t) (j + t) := by
  unfold Adj
  rw [show i + t + half m = i + half m + t by abel,
    show i + half m + t + 1 = i + half m + 1 + t by abel,
    show i + half m + t - 1 = i + half m - 1 + t by abel,
    show i + t - 1 = i - 1 + t by abel]
  simp only [add_left_inj]

theorem Contacts.shift (h : Contacts s z) (t : Fin (2 * m)) :
    Contacts (fun i => s (i + t)) (fun i => z (i + t)) := by
  intro i j
  rw [Adj.shift]
  exact h _ _

theorem Contacts.canonicalize (h : Contacts s z) (hs : Balanced s) :
    ∃ t : Fin (2 * m), Contacts (canonical m) (fun i => z (i + t)) := by
  obtain ⟨t, ht⟩ := hs.to_canonical
  exact ⟨t, (funext ht : (fun i => s (i + t)) = canonical m) ▸ h.shift t⟩

theorem canonicalize (hf : Feasible z) (hi : Function.Injective z)
    (h : Contacts s z) (hs : Balanced s) :
    ∃ t : Fin (2 * m), Canonical (fun i => z (i + t)) := by
  obtain ⟨t, ht⟩ := h.canonicalize hs
  exact ⟨t, fun i j => hf _ _, fun _ _ he => add_right_cancel (hi he), ht⟩

/-- Word induced by reversing the vertex order. -/
def mirror (s : Fin (2 * m) → Bool) (i : Fin (2 * m)) := !(s (-i - 1))

theorem mirror_extend (m : ℕ) [NeZero m] (f : ℕ → Bool) :
    mirror (extend m f) = extend m (fun i => f (m - 1 - i)) := by
  funext i
  unfold mirror extend
  rw [← rev_slot, Fin.val_rev]
  split_ifs <;> first
    | omega
    | rw [Bool.not_not]; apply congrArg f; omega
    | apply congrArg Bool.not; apply congrArg f; omega

theorem mirror_canonical : mirror (canonical m) = canonical m :=
  funext canonical_reflect

theorem Anti.mirror (h : Anti s) : Anti (Word.mirror s) := by
  intro i
  unfold Word.mirror
  rw [show -(i + half m) - 1 = -i - 1 + half m by
    rw [neg_add, neg_half]; abel, h (-i - 1)]

theorem Adj.mirror : Adj (Word.mirror s) i j ↔ Adj s (-i) (-j) := by
  have h₁ : -j = -i + half m ↔ j = i + half m := by
    rw [neg_eq_iff_eq_neg, neg_add, neg_neg, neg_half]
  have h₂ : -j = -i + half m + 1 ↔ j = i + half m - 1 := by
    rw [neg_eq_iff_eq_neg, neg_add, neg_add, neg_neg, neg_half, sub_eq_add_neg]
  have h₃ : -j = -i + half m - 1 ↔ j = i + half m + 1 := by
    rw [neg_eq_iff_eq_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg, neg_half, neg_neg]
  simp only [Adj, Word.mirror, h₁, h₂, h₃, show -(i - 1) - 1 = -i by abel,
    Bool.not_eq_false_eq_eq_true, Bool.not_eq_true_eq_eq_false]
  rw [or_comm (a := s (-i - 1) = true ∧ j = i + half m + 1)]

theorem Contacts.mirror (h : Contacts s z) :
    Contacts (Word.mirror s) (fun i => z (-i)) := by
  intro i j
  rw [Adj.mirror]
  exact h _ _

theorem Canonical.mirror (h : Canonical z) : Canonical (fun i => z (-i)) := by
  refine ⟨fun i j => h.1 _ _, fun _ _ e => neg_injective (h.2.1 e), ?_⟩
  simpa only [mirror_canonical] using h.2.2.mirror

theorem Canonical.third (h : Canonical z) (hm : 3 ∣ m)
    (t : Fin (2 * m)) (ht : t.val = 2 * m / 3) :
    Canonical (fun i => z (i + t)) := by
  refine ⟨fun i j => h.1 _ _, fun _ _ e => add_right_cancel (h.2.1 e), ?_⟩
  have hword : (fun i => canonical m (i + t)) = canonical m :=
    funext (canonical_third hm t ht)
  simpa only [hword] using h.2.2.shift t

theorem Contacts.opposite (h : Contacts s z) (i : Fin (2 * m)) :
    ‖z i - z (i + half m)‖ = 2 :=
  (h _ _).mpr (.inl rfl)

theorem Contacts.crossing (h : Contacts s z) (i : Fin (2 * m)) :
    ‖z (Word.crossing s i).1 - z (Word.crossing s i).2‖ = 2 := by
  cases hi : s i
  · simpa [Word.crossing, hi] using
      (h i (i + half m + 1)).mpr (.inr (.inl ⟨hi, rfl⟩))
  · simp only [Word.crossing, hi, ite_true]
    apply (h _ _).mpr
    right; right
    exact ⟨by simpa using hi, by abel⟩

theorem Contacts.endpoints (h : Contacts s z) (i : Fin (2 * m)) :
    ‖z (Word.endpoints s i).1 - z (Word.endpoints s i).2‖ = 2 := by
  unfold Word.endpoints
  split
  · exact h.opposite i
  · exact h.crossing (i + half m)

end Erdos1045.Word
