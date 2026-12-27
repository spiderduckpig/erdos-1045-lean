module

public import Diameter.AlgebraLarge
public import Diameter.AlgebraMatching
public import Diameter.AlgebraPlacement

/-!
# Contacts and orbits at even orders at least 128

The contact graph, uniqueness of the diameter pairing, number of
canonical enumerations and upper bound on symmetries follow from
the balanced-word theorem alone. Equality in the symmetry bound
and transitivity of direct motions follow from chart uniqueness.
-/

@[expose] public section

namespace Erdos1045

namespace Word

variable {m : ℕ} [NeZero m] {x z : Fin (2*m) → ℂ}

theorem leaves_large (hn : 128 ≤ 2*m) (hx : Optimal x) :
    (leaves x).card = 3 := by
  obtain ⟨e, _, hc⟩ := canonical_order_large hn hx
  rw [← leaves_reindex x e]
  exact hc.2.2.leaves_balanced (balanced_canonical (by omega))

theorem pairing_large (hn : 128 ≤ 2*m) (hx : Optimal x) :
    ∃ p : Equiv.Perm (Fin (2*m)), Function.Involutive p ∧
      (∀ i, ‖x i - x (p i)‖ = 2) ∧
      ∀ q : Equiv.Perm (Fin (2*m)), (∀ i, ‖x i - x (q i)‖ = 2) → q = p := by
  obtain ⟨e, _, hc⟩ := canonical_order_large hn hx
  exact hc.2.2.unique_pairing (anti_canonical m)

theorem placements_large (hn : 128 ≤ 2*m) (hx : Optimal x) :
    (placements x).card = if 3 ∣ m then 3 else 1 := by
  obtain ⟨e, ho, hc⟩ := canonical_order_large hn hx
  exact card_placements (by omega) ⟨e, mem_placements.mpr ⟨ho, hc.2.2⟩⟩

theorem symmetry_le_large (hn : 128 ≤ 2*m) (hx : Optimal x) :
    Nat.card {p : Equiv.Perm (Fin (2*m)) // SameDistances x (x ∘ p)} ≤
      if 3 ∣ m then 6 else 2 := by
  obtain ⟨e, ho, hc⟩ := canonical_order_large hn hx
  have hd : SameDistances (x ∘ e) (x ∘ e) := fun _ _ => rfl
  exact hd.symmetries_card.le.trans (hc.symmetry_le (by omega) ho)

end Word

open Word

/-- Contact geometry in an arbitrary labeling. The diameter pairing is
unique even among permutations that need not be involutions. -/
structure LargeContacts {n : ℕ} (x : Fin n → ℂ) : Prop where
  order : ∃ e : Equiv.Perm (Fin n), BoundaryOrder (x ∘ e)
  edges : (diameterEdges x).card = n
  connected : (diameterGraph x).Connected
  graph : ThreeLeaf x (2*width (n/2)-1) (2*(n/2-2*width (n/2))-1) (2*width (n/2)-1)
  leaves_card : (leaves x).card = 3
  pairing : ∃ p : Equiv.Perm (Fin n), Function.Involutive p ∧
      (∀ i, ‖x i - x (p i)‖ = 2) ∧
      ∀ q : Equiv.Perm (Fin n), (∀ i, ‖x i - x (q i)‖ = 2) → q = p
  symmetry_le : Nat.card {p : Equiv.Perm (Fin n) // SameDistances x (x ∘ p)} ≤
      if 6 ∣ n then 6 else 2

theorem even_large_contacts {n : ℕ} (hn : 128 ≤ n) (he : Even n)
    {x : Fin n → ℂ} (hx : Optimal x) : LargeContacts x := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  subst n
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨e, ho, _⟩ := canonical_order_large hn hx
  refine ⟨⟨e, ho⟩, hx.diameterEdges_card_any (by omega), (hx.diameter_graph (by omega)).1,
    ?_, leaves_large hn hx, pairing_large hn hx, ?_⟩
  · rw [show 2*m/2 = m by omega]
    exact graph_large hn hx
  · simp only [show 6 ∣ 2*m ↔ 3 ∣ m by omega]
    exact symmetry_le_large hn hx

/-- The full orbit statement, expressed without a choice of half-order. -/
structure LargeOrbit {n : ℕ} (z : Fin n → ℂ) : Prop where
  optimal : Optimal z
  value : M n = Δ z
  order : BoundaryOrder z
  gauge : Gauge z
  direct : ∀ x : Fin n → ℂ, Optimal x ↔ ∃ (e : Equiv.Perm (Fin n)) (a u : ℂ),
    ‖u‖ = 1 ∧ ∀ i, x (e i) = a + u*z i
  congruent : ∀ ⦃x y : Fin n → ℂ⦄, Optimal x → Optimal y →
    ∃ e : Equiv.Perm (Fin n), Motion (x ∘ e) y
  contacts : ∀ ⦃x : Fin n → ℂ⦄, Optimal x → LargeContacts x
  symmetries : ∀ ⦃x : Fin n → ℂ⦄, Optimal x →
    Nat.card {p : Equiv.Perm (Fin n) // SameDistances x (x ∘ p)} =
      if 6 ∣ n then 6 else 2

theorem Word.Description.largeOrbit {m : ℕ} [NeZero m] {z : Fin (2*m) → ℂ}
    (d : Description z) (hn : 128 ≤ 2*m) : LargeOrbit z := by
  refine ⟨d.optimal, d.value, d.realization.order, d.realization.gauge, d.direct_iff,
    fun _ _ hx hy => d.congruent hx hy, fun _ hx => even_large_contacts hn (even_two_mul m) hx,
    fun x hx => ?_⟩
  simp only [show 6 ∣ 2*m ↔ 3 ∣ m by omega]
  exact d.symmetries_of_optimal (by omega) hx

theorem Word.orbit_of_chart_large {m : ℕ} [NeZero m] (hn : 128 ≤ 2*m)
    (hu : CanonicalUnique m) : ∃! z : Fin (2*m) → ℂ, Description z ∧ LargeOrbit z := by
  obtain ⟨z, hd, hu'⟩ := exists_unique_description_of_chart hn hu
  exact ⟨z, ⟨hd, hd.largeOrbit hn⟩, fun _ h => hu' _ h.1⟩

end Erdos1045
