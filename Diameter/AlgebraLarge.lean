module

public import Diameter.FrozenLarge
public import Diameter.WordGlobal
public import Diameter.WordExact

/-!
# Canonicalization of every even optimum from order 128

All optimal configurations have the balanced three-run diameter graph.
The geometric reduction does not require uniqueness of the maximizer.
Uniqueness in the single normalized chart then implies the full
description, including all rigid motions and the exact value.
-/

@[expose] public section

namespace Erdos1045.Word

variable {m : ℕ} [NeZero m] {x y : Fin (2*m) → ℂ}

theorem noLong_large (hn : 128 ≤ 2*m) : NoLong m :=
  fun _ hx ho _ => Cone.no_long_large hn ho hx

theorem selects_large (hn : 128 ≤ 2*m) : Selects m :=
  fun _ _ hx hr => Frozen.balanced_large hn hr.order hx hr.anti hr.contacts

/-- The sign word on an ordered optimizer is uniquely determined and balanced. -/
theorem contacts_balanced_large (hn : 128 ≤ 2*m) (ho : BoundaryOrder x) (hx : Optimal x) :
    ∃! s, Balanced s ∧ Contacts s x := by
  obtain ⟨s, ⟨ha, hc⟩, _⟩ := Cone.contacts_large hn ho hx
  exact ⟨s, ⟨Frozen.balanced_large hn ho hx ha hc, hc⟩,
    fun _ ht => Contacts.unique (by omega) ht.2 hc⟩

/-- No rigid motion is needed to put the contacts in canonical order. -/
theorem canonical_order_large (hn : 128 ≤ 2*m) (hx : Optimal x) :
    ∃ e : Equiv.Perm (Fin (2*m)), BoundaryOrder (x ∘ e) ∧ Canonical (x ∘ e) := by
  obtain ⟨e, ho, hop⟩ := hx.exists_boundaryOrder (by omega)
  obtain ⟨t, ht⟩ := Frozen.canonical_large hn ho hop
  exact ⟨(Equiv.addRight t).trans e, shift_order ho t, ht⟩

/-- The odd cycle has length 2m−3 with exactly three pendant edges. -/
theorem graph_large (hn : 128 ≤ 2*m) (hx : Optimal x) :
    ThreeLeaf x (2*width m-1) (2*(m-2*width m)-1) (2*width m-1) := by
  obtain ⟨e, _, hc⟩ := canonical_order_large hn hx
  exact ThreeLeaf.reindex e (hc.threeLeaf (by omega))

/-- A permutation and a rigid motion suffice to put any optimum in the
normalized chart for the explicit balanced word. -/
theorem reduce_large (hn : 128 ≤ 2*m) (hx : Optimal x) :
    ∃ (e : Equiv.Perm (Fin (2*m))) (z : Fin (2*m) → ℂ),
      Optimal z ∧ Realization (canonical m) z ∧ SameDistances (x ∘ e) z :=
  (noLong_large hn).reduce (by omega) (selects_large hn) hx

theorem motion_large (hn : 128 ≤ 2*m) (hx : Optimal x) :
    ∃ (e : Equiv.Perm (Fin (2*m))) (z : Fin (2*m) → ℂ),
      Optimal z ∧ Realization (canonical m) z ∧ Motion (x ∘ e) z := by
  obtain ⟨e, z, hz, hr, hd⟩ := reduce_large hn hx
  exact ⟨e, z, hz, hr, hd.motion ((hx.comp_perm e).injective.ne (half_ne_zero m))⟩

theorem canonical_optimal_large (hn : 128 ≤ 2*m) :
    ∃ z, Optimal z ∧ Realization (canonical m) z := by
  obtain ⟨x, hx⟩ := exists_optimal (2*m)
  obtain ⟨_, z, hz, hr, _⟩ := reduce_large hn hx
  exact ⟨z, hz, hr⟩

/-- The remaining analytic statement is equality in the normalized chart. -/
def CanonicalUnique (m : ℕ) [NeZero m] : Prop :=
  ∀ ⦃x y : Fin (2*m) → ℂ⦄, Optimal x → Realization (canonical m) x →
    Optimal y → Realization (canonical m) y → x = y

theorem description_of_chart_large (hn : 128 ≤ 2*m) (hu : CanonicalUnique m)
    (hx : Optimal x) (hr : Realization (canonical m) x) : Description x :=
  (noLong_large hn).description (by omega) (selects_large hn)
    (fun _ hy h => hu hy h hx hr)

theorem exists_unique_description_of_chart (hn : 128 ≤ 2*m) (hu : CanonicalUnique m) :
    ∃! z : Fin (2*m) → ℂ, Description z := by
  obtain ⟨z, hz, hr⟩ := canonical_optimal_large hn
  exact ⟨z, description_of_chart_large hn hu hz hr,
    fun _ hd => hu hd.optimal hd.realization hz hr⟩

end Erdos1045.Word
