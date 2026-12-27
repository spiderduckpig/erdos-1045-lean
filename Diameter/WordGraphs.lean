module

public import Diameter.WordGeometry
public import Diameter.WordNarrowGrid

/-!
# The optimal diameter graph for every even order at least 34

Every maximizer has one odd cycle of length n−3 with three pendant
edges. In boundary order the three vertices with a single diameter
partner lie at the nearest integer thirds of the order.
-/

@[expose] public section

namespace Erdos1045

namespace Word

variable {m : ℕ} [NeZero m] {x : Fin (2 * m) → ℂ}

theorem selects_ge34 (hn : 34 ≤ 2 * m) : Selects m := by
  rcases le_or_gt m 63 with hu | hu
  · exact selects_finite (by omega) hu
  · exact selects_large (by omega)

theorem noLong_ge34 (hn : 34 ≤ 2 * m) : NoLong m := by
  rcases le_or_gt m 63 with hu | hu
  · exact noLong_finite (by omega) hu
  · exact noLong_large (by omega)

theorem contacts_balanced_ge34 (hn : 34 ≤ 2 * m) (ho : BoundaryOrder x) (hx : Optimal x) :
    ∃! s, Balanced s ∧ Contacts s x :=
  (selects_ge34 hn).ordered (by omega) (noLong_ge34 hn) ho hx

theorem canonical_order_ge34 (hn : 34 ≤ 2 * m) (hx : Optimal x) :
    ∃ e : Equiv.Perm (Fin (2 * m)), BoundaryOrder (x ∘ e) ∧ Canonical (x ∘ e) :=
  (selects_ge34 hn).canonical_order (by omega) (noLong_ge34 hn) hx

theorem placements_ge34 (hn : 34 ≤ 2 * m) (hx : Optimal x) :
    (placements x).card = if 3 ∣ m then 3 else 1 := by
  obtain ⟨e, ho, hc⟩ := canonical_order_ge34 hn hx
  exact card_placements (by omega) ⟨e, mem_placements.mpr ⟨ho, hc.2.2⟩⟩

theorem canonical_optimal_ge34 (hn : 34 ≤ 2 * m) :
    ∃ z, Optimal z ∧ Realization (canonical m) z :=
  (selects_ge34 hn).exists_realization (by omega) (noLong_ge34 hn)

end Word

open Word

variable {n : ℕ} {x : Fin n → ℂ}

theorem Optimal.even_contacts (hx : Optimal x) (hn : 34 ≤ n) (he : Even n) :
    LargeContacts x := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  subst n
  have : NeZero m := ⟨by omega⟩
  exact (selects_ge34 hn).contactGeometry (by omega) (noLong_ge34 hn) hx

theorem Optimal.three_leaf (hx : Optimal x) (hn : 34 ≤ n) (he : Even n) :
    ThreeLeaf x (2 * width (n / 2) - 1) (2 * (n / 2 - 2 * width (n / 2)) - 1)
      (2 * width (n / 2) - 1) :=
  (hx.even_contacts hn he).graph

theorem Optimal.leaf_count (hx : Optimal x) (hn : 34 ≤ n) (he : Even n) :
    (leaves x).card = 3 :=
  (hx.even_contacts hn he).leaves_card

theorem Optimal.spaced_leaves (hx : Optimal x) (hn : 34 ≤ n) (he : Even n)
    (ho : BoundaryOrder x) :
    ∃ t : Fin n, ∀ i : Fin n, (∃! j, ‖x (i + t) - x j‖ = 2) ↔
      i.val = 0 ∨ i.val = (n + 1) / 3 ∨ i.val = (2 * n + 1) / 3 := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  subst n
  have : NeZero m := ⟨by omega⟩
  obtain ⟨t, ht⟩ := (selects_ge34 hn).spaced (by omega) (noLong_ge34 hn) ho hx
  refine ⟨t, fun i => ?_⟩
  rw [← mem_leaves, ht]
  unfold width
  omega

end Erdos1045
