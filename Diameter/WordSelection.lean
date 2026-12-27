module

public import Diameter.WordGlobal
public import Diameter.WordSpacing
import Diameter.BuildGroup0318

/-!
# Geometric consequences of selecting the balanced orbit

These conclusions about the contacts and the locations of leaves do not
require uniqueness of the optimal polygon.
-/

@[expose] public section

namespace Erdos1045.Word

variable {m : ℕ} [NeZero m] {x : Fin (2 * m) → ℂ}

theorem NoLong.ordered (h : NoLong m) (hm : 2 ≤ m)
    (ho : BoundaryOrder x) (hx : Optimal x) :
    ∃! s, Anti s ∧ Contacts s x := by
  obtain ⟨hg, hb, hd⟩ := normalize_ccw hm ho
  obtain ⟨s, hs, _⟩ := (noLong_iff_realization hm).mp h _ (hd.optimal hx) hb hg
  have hc := hd.symm.contacts hs.contacts
  exact ⟨s, ⟨hs.anti, hc⟩, fun _ ht => Contacts.unique hm ht.2 hc⟩

theorem Selects.ordered (hs : Selects m) (hm : 2 ≤ m) (h : NoLong m)
    (ho : BoundaryOrder x) (hx : Optimal x) :
    ∃! s, Balanced s ∧ Contacts s x := by
  obtain ⟨s, ⟨ha, hc⟩, _⟩ := h.ordered hm ho hx
  obtain ⟨hz, hr⟩ := realize_normalize hm hx ho ha hc
  exact ⟨s, ⟨hs _ _ hz hr, hc⟩, fun _ ht => Contacts.unique hm ht.2 hc⟩

theorem Selects.spaced (hs : Selects m) (hm : 3 ≤ m) (h : NoLong m)
    (ho : BoundaryOrder x) (hx : Optimal x) : SpacedLeaves x := by
  obtain ⟨s, ⟨ha, hc⟩, _⟩ := h.ordered (by omega) ho hx
  obtain ⟨hz, hr⟩ := realize_normalize (by omega) hx ho ha hc
  exact (hc.balanced_iff_spaced hm ha).mp (hs _ _ hz hr)

theorem Selects.canonical_order (hs : Selects m) (hm : 3 ≤ m) (h : NoLong m)
    (hx : Optimal x) :
    ∃ e : Equiv.Perm (Fin (2 * m)), BoundaryOrder (x ∘ e) ∧ Canonical (x ∘ e) := by
  obtain ⟨e, ho, hop⟩ := hx.exists_boundaryOrder (by omega)
  obtain ⟨s, ⟨hb, hc⟩, _⟩ := hs.ordered (by omega) h ho hop
  obtain ⟨t, ht⟩ := canonicalize hop.1 hop.injective hc hb
  exact ⟨(Equiv.addRight t).trans e, shift_order ho t, ht⟩

theorem Selects.graph (hs : Selects m) (hm : 3 ≤ m) (h : NoLong m)
    (hx : Optimal x) :
    ThreeLeaf x (2 * width m - 1) (2 * (m - 2 * width m) - 1) (2 * width m - 1) := by
  obtain ⟨e, _, hc⟩ := hs.canonical_order hm h hx
  exact ThreeLeaf.reindex e (hc.threeLeaf hm)

theorem Selects.exists_realization (hs : Selects m) (hm : 3 ≤ m) (h : NoLong m) :
    ∃ z, Optimal z ∧ Realization (canonical m) z := by
  obtain ⟨x, hx⟩ := exists_optimal (2 * m)
  obtain ⟨_, z, hz, hr, _⟩ := h.reduce hm hs hx
  exact ⟨z, hz, hr⟩

end Erdos1045.Word
