module

public import Diameter.AlgebraGlobal
public import Diameter.FrozenUnique

/-!
# The maximizing configuration at all even orders at least 128

The canonical contact pattern and uniqueness in the normalized chart
give a single representative and classify its entire geometric orbit.
-/

@[expose] public section

namespace Erdos1045

namespace Word

variable {m : ℕ} [NeZero m]

theorem unique_chart_large (hn : 128 ≤ 2*m) : CanonicalUnique m :=
  fun {_ _} hx hr hy hs => Frozen.unique_large hn hx hr hy hs

/-- There is exactly one normalized optimizer with the canonical contacts. -/
theorem description_large (hn : 128 ≤ 2*m) :
    ∃! z : Fin (2*m) → ℂ, Description z :=
  exists_unique_description_of_chart hn (unique_chart_large hn)

theorem classification_large (hn : 128 ≤ 2*m) :
    ∃! z : Fin (2*m) → ℂ, Description z ∧ LargeOrbit z :=
  orbit_of_chart_large hn (unique_chart_large hn)

theorem canonical_description_large (hn : 128 ≤ 2*m) {z : Fin (2*m) → ℂ} :
    Description z ↔ Optimal z ∧ Realization (canonical m) z :=
  ⟨fun d => ⟨d.optimal, d.realization⟩,
   fun h => description_of_chart_large hn (unique_chart_large hn) h.1 h.2⟩

theorem normalized_large (hn : 128 ≤ 2*m) {z : Fin (2*m) → ℂ} (d : Description z)
    {x : Fin (2*m) → ℂ} (hx : Optimal x) {e : Equiv.Perm (Fin (2*m))}
    (he : e ∈ placements x) : normalize (x ∘ e) = z := by
  obtain ⟨hy, hr⟩ := placement_realizes (by omega) hx he
  exact unique_chart_large hn hy hr d.optimal d.realization

end Word

/-- Existence, exact value, symmetry count and uniqueness up to direct
motions and relabeling for every even order at least 128. -/
theorem even_large {n : ℕ} (hn : 128 ≤ n) (he : Even n) :
    ∃ z : Fin n → ℂ, LargeOrbit z := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  subst n
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨z, hd, _⟩ := Word.description_large hn
  exact ⟨z, hd.largeOrbit hn⟩

theorem even_large_symmetry {n : ℕ} (hn : 128 ≤ n) (he : Even n)
    {x : Fin n → ℂ} (hx : Optimal x) :
    Nat.card {p : Equiv.Perm (Fin n) // Word.SameDistances x (x ∘ p)} =
      if 6 ∣ n then 6 else 2 := by
  obtain ⟨_, h⟩ := even_large hn he
  exact h.symmetries hx

theorem even_large_congruent {n : ℕ} (hn : 128 ≤ n) (he : Even n)
    {x y : Fin n → ℂ} (hx : Optimal x) (hy : Optimal y) :
    ∃ e : Equiv.Perm (Fin n), Word.Motion (x ∘ e) y := by
  obtain ⟨_, h⟩ := even_large hn he
  exact h.congruent hx hy

end Erdos1045
