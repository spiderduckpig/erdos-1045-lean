module

public import Diameter.WordSelection
public import Diameter.AlgebraGlobal

/-!
# Contact geometry and the full orbit from the sign selection

The number of symmetries is bounded by the possible placements of the
canonical word. If the optimizer is unique up to motion and relabeling,
the reflection and the allowed rotations attain the bound.
-/

@[expose] public section

namespace Erdos1045.Word

variable {m : ℕ} [NeZero m] {x z : Fin (2 * m) → ℂ}

theorem contacts_of_labeled (hm : 3 ≤ m) (hx : Optimal x) {e : Equiv.Perm (Fin (2 * m))}
    (hc : Contacts (canonical m) (x ∘ e))
    (hs : Nat.card {p : Equiv.Perm (Fin (2 * m)) // SameDistances x (x ∘ p)} ≤
      if 3 ∣ m then 6 else 2) : LargeContacts x := by
  obtain ⟨g, ho, _⟩ := hx.exists_boundaryOrder (by omega)
  have hp := hx.comp_perm e
  have hk : Canonical (x ∘ e) := ⟨hp.1, hp.injective, hc⟩
  refine ⟨⟨g, ho⟩, hx.diameterEdges_card_any (by omega), (hx.diameter_graph (by omega)).1,
    ?_, ?_, hc.unique_pairing (anti_canonical m), ?_⟩
  · rw [show 2 * m / 2 = m by omega]
    exact ThreeLeaf.reindex e (hk.threeLeaf hm)
  · rw [← leaves_reindex x e]
    exact hc.leaves_balanced (balanced_canonical hm)
  · simpa only [show 6 ∣ 2 * m ↔ 3 ∣ m by omega] using hs

theorem Selects.contactGeometry (hs : Selects m) (hm : 3 ≤ m) (hn : NoLong m)
    (hx : Optimal x) : LargeContacts x := by
  obtain ⟨e, ho, hc⟩ := hs.canonical_order hm hn hx
  have hd : SameDistances (x ∘ e) (x ∘ e) := fun _ _ => rfl
  exact contacts_of_labeled hm hx hc.2.2 (hd.symmetries_card.le.trans (hc.symmetry_le hm ho))

theorem Description.contactGeometry (hd : Description z) (hm : 3 ≤ m) (hx : Optimal x) :
    LargeContacts x := by
  obtain ⟨e, he⟩ := (hd.unique x).mp hx
  exact contacts_of_labeled hm hx (he.sameDistances.symm.contacts hd.realization.contacts)
    (hd.symmetries_of_optimal hm hx).le

theorem Description.fullOrbit (hd : Description z) (hm : 3 ≤ m) : LargeOrbit z := by
  refine ⟨hd.optimal, hd.value, hd.realization.order, hd.realization.gauge, hd.direct_iff,
    fun _ _ hx hy => hd.congruent hx hy, fun _ hx => hd.contactGeometry hm hx,
    fun x hx => ?_⟩
  simpa only [show 6 ∣ 2 * m ↔ 3 ∣ m by omega] using hd.symmetries_of_optimal hm hx

end Erdos1045.Word
