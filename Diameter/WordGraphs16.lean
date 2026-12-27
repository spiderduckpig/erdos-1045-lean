module

public import Diameter.WordDescriptions
public import Diameter.WordGraphs

/-!
# Combining the nine low-order descriptions with the general contact theorem

The contact statement at order 34 and above does not require a stationary
root. The nine preceding orders each use one described polygon.
-/

@[expose] public section

namespace Erdos1045

namespace Word.Descriptions16_32

variable {m : ℕ} [NeZero m] {x : Fin (2 * m) → ℂ}

theorem selects_ge16 (h : Descriptions16_32) (hn : 16 ≤ 2 * m) : Selects m := by
  rcases le_or_gt m 16 with hu | hu
  · exact h.selects (by omega) hu
  · exact selects_ge34 (by omega)

theorem noLong_ge16 (h : Descriptions16_32) (hn : 16 ≤ 2 * m) : NoLong m := by
  rcases le_or_gt m 16 with hu | hu
  · exact h.noLong (by omega) hu
  · exact noLong_ge34 (by omega)

theorem canonical_order (h : Descriptions16_32) (hn : 16 ≤ 2 * m) (hx : Optimal x) :
    ∃ e : Equiv.Perm (Fin (2 * m)), BoundaryOrder (x ∘ e) ∧ Canonical (x ∘ e) :=
  (h.selects_ge16 hn).canonical_order (by omega) (h.noLong_ge16 hn) hx

theorem contacts_balanced (h : Descriptions16_32) (hn : 16 ≤ 2 * m)
    (ho : BoundaryOrder x) (hx : Optimal x) : ∃! s, Balanced s ∧ Contacts s x :=
  (h.selects_ge16 hn).ordered (by omega) (h.noLong_ge16 hn) ho hx

theorem canonical_optimal (h : Descriptions16_32) (hn : 16 ≤ 2 * m) :
    ∃ z, Optimal z ∧ Realization (canonical m) z :=
  (h.selects_ge16 hn).exists_realization (by omega) (h.noLong_ge16 hn)

theorem placements_card (h : Descriptions16_32) (hn : 16 ≤ 2 * m) (hx : Optimal x) :
    (placements x).card = if 3 ∣ m then 3 else 1 := by
  obtain ⟨e, ho, hc⟩ := h.canonical_order hn hx
  exact card_placements (by omega) ⟨e, mem_placements.mpr ⟨ho, hc.2.2⟩⟩

theorem orbit {n : ℕ} (h : Descriptions16_32) (hl : 16 ≤ n) (hu : n ≤ 32)
    (he : Even n) : ∃ z : Fin n → ℂ, LargeOrbit z := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  subst n
  have : NeZero m := ⟨by omega⟩
  obtain ⟨z, d⟩ := h.description (by omega : 8 ≤ m) (by omega)
  exact ⟨z, d.fullOrbit (by omega)⟩

end Word.Descriptions16_32

open Word

variable {n : ℕ} {x : Fin n → ℂ}

theorem Optimal.even_contacts16 (hx : Optimal x) (h : Descriptions16_32)
    (hn : 16 ≤ n) (he : Even n) : LargeContacts x := by
  rcases le_or_gt n 32 with hu | hu
  · obtain ⟨_, d⟩ := h.orbit hn hu he
    exact d.contacts hx
  · obtain ⟨m, hm⟩ := he
    exact hx.even_contacts (by omega) ⟨m, hm⟩

theorem Optimal.spaced_leaves16 (hx : Optimal x) (h : Descriptions16_32)
    (hn : 16 ≤ n) (he : Even n) (ho : BoundaryOrder x) :
    ∃ t : Fin n, ∀ i : Fin n, (∃! j, ‖x (i + t) - x j‖ = 2) ↔
      i.val = 0 ∨ i.val = (n + 1) / 3 ∨ i.val = (2 * n + 1) / 3 := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  subst n
  have : NeZero m := ⟨by omega⟩
  obtain ⟨t, ht⟩ := (h.selects_ge16 hn).spaced (by omega) (h.noLong_ge16 hn) ho hx
  refine ⟨t, fun i => ?_⟩
  rw [← mem_leaves, ht]
  unfold width
  omega

end Erdos1045
