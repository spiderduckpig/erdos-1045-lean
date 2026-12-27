module

public import Diameter.WordEdges
public import Diameter.GraphRelabel
import Diameter.BuildAfterConvexLowStep

/-!
# Recovering all contacts from the prescribed equations

For a feasible injective list the indexed diameter equations already
exclude extra diameters. No equilibrium, ordering or optimality hypothesis
is needed for this implication.
-/

@[expose] public section

namespace Erdos1045.Word

open Finset

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool} {z : Fin (2 * m) → ℂ}

/-- Increasing representative of an indexed pair. -/
def orderedEdge (s : Fin (2 * m) → Bool) (k : Fin (2 * m)) :=
  if (endpoints s k).1 < (endpoints s k).2 then endpoints s k else (endpoints s k).swap

theorem orderedEdge_at (s : Fin (2 * m) → Bool) (k : Fin (2 * m)) :
    EdgeAt s k (orderedEdge s k).1 (orderedEdge s k).2 := by
  unfold orderedEdge
  split
  · exact .inl rfl
  · exact .inr rfl

theorem orderedEdge_injective (s : Fin (2 * m) → Bool) : Function.Injective (orderedEdge s) := by
  intro k l h
  have hk := orderedEdge_at s k
  rw [h] at hk
  exact hk.unique (orderedEdge_at s l)

theorem orderedEdge_image (hf : Feasible z) (hi : Function.Injective z)
    (he : ∀ k, ‖z (endpoints s k).1 - z (endpoints s k).2‖ = 2) :
    univ.image (orderedEdge s) = diameterEdges z := by
  apply eq_of_subset_of_card_le
  · intro e h
    obtain ⟨k, _, rfl⟩ := mem_image.mp h
    rw [mem_edgesUp, diameterGraph_adj]
    unfold orderedEdge
    split
    · exact ⟨‹_›, he k⟩
    · rename_i hle
      have hn : (endpoints s k).1 ≠ (endpoints s k).2 := by
        intro h
        have hd := he k
        simp [h] at hd
      exact ⟨lt_of_le_of_ne (le_of_not_gt hle) hn.symm, (norm_sub_rev _ _).trans (he k)⟩
  · rw [card_image_of_injective _ (orderedEdge_injective s), card_univ, Fintype.card_fin]
    exact diameterEdges_card_le_any hf hi

theorem contacts_iff_endpoints (hs : Anti s) (hf : Feasible z) (hi : Function.Injective z) :
    Contacts s z ↔ ∀ k, ‖z (endpoints s k).1 - z (endpoints s k).2‖ = 2 := by
  refine ⟨Contacts.endpoints, fun he => ?_⟩
  have him := orderedEdge_image hf hi he
  have hord (i j : Fin (2 * m)) (hij : i < j) (hd : ‖z i - z j‖ = 2) : Adj s i j := by
    have hmem : (i, j) ∈ diameterEdges z := mem_edgesUp.mpr ⟨hij, hd⟩
    rw [← him] at hmem
    obtain ⟨k, _, hk⟩ := mem_image.mp hmem
    have ha := (orderedEdge_at s k).adj hs
    rw [hk] at ha
    exact ha
  intro i j
  constructor
  · intro hd
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hord _ _ hij hd
    · simp at hd
    · exact (hord _ _ hji ((norm_sub_rev _ _).trans hd)).symm hs
  · intro ha
    obtain ⟨k, hk⟩ := (adj_iff_edgeAt hs i j).mp ha
    have hd := he k
    rcases hk with hk | hk <;> rw [hk] at hd
    · exact hd
    · exact (norm_sub_rev _ _).trans hd

theorem canonical_iff_endpoints :
    Canonical z ↔ Feasible z ∧ Function.Injective z ∧
      ∀ k, ‖z (endpoints (canonical m) k).1 - z (endpoints (canonical m) k).2‖ = 2 := by
  constructor
  · exact fun h => ⟨h.1, h.2.1, h.2.2.endpoints⟩
  · rintro ⟨hf, hi, he⟩
    exact ⟨hf, hi, (contacts_iff_endpoints (anti_canonical m) hf hi).mpr he⟩

theorem Contacts.card (h : Contacts s z) (hf : Feasible z) (hi : Function.Injective z) :
    (diameterEdges z).card = 2 * m := by
  rw [← orderedEdge_image hf hi h.endpoints, card_image_of_injective _ (orderedEdge_injective s),
    card_univ, Fintype.card_fin]

end Erdos1045.Word
