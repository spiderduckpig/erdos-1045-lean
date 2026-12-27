module

public import Diameter.WordDirect
public import Diameter.WordFinal12
public import Diameter.WordFinal14
public import Diameter.WordGraphs16
import Diameter.BuildGroup0440

/-!
# The two short lists and the classification at higher even orders

The orbit, leaf rigidity and symmetry statements at twelve and fourteen
use the stationary equations for those two orders directly.
-/

@[expose] public section

namespace Erdos1045

namespace Word

variable {m : ℕ} [NeZero m]

theorem unique12_14 (hl : 6 ≤ m) (hu : m ≤ 7) :
    ∃! z : Fin (2 * m) → ℂ, Description z := by
  rcases (show m = 6 ∨ m = 7 by omega) with rfl | rfl
  · exact Secant.Order12.result.unique_description (by decide)
  · exact Secant.Order14.result.unique_description (by decide)

theorem orbit12_14 {n : ℕ} (hl : 12 ≤ n) (hu : n ≤ 14) (he : Even n) :
    ∃ z : Fin n → ℂ, LargeOrbit z := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  subst n
  have : NeZero m := ⟨by omega⟩
  obtain ⟨z, d, _⟩ := unique12_14 (by omega : 6 ≤ m) (by omega)
  exact ⟨z, d.fullOrbit (by omega)⟩

theorem EvenClassification.normalized12 (h : EvenClassification) (hl : 6 ≤ m) :
    ∃! z : Fin (2 * m) → ℂ, Description z := by
  rcases le_or_gt m 7 with hu | hu
  · exact unique12_14 hl hu
  · exact h.normalized m hu

theorem EvenClassification.orbit12 (h : EvenClassification) {n : ℕ} (hl : 12 ≤ n)
    (he : Even n) : ∃ z : Fin n → ℂ, LargeOrbit z := by
  rcases le_or_gt n 14 with hu | hu
  · exact orbit12_14 hl hu he
  obtain ⟨k, hk⟩ := he
  exact h.orbit n (by omega) ⟨k, hk⟩

theorem EvenClassification.signs12 (h : EvenClassification) (hl : 6 ≤ m)
    (s : Fin (2 * m) → Bool) : Balanced s ↔ ∃! x, Optimal x ∧ Realization s x := by
  obtain ⟨_, d, _⟩ := h.normalized12 hl
  exact d.balanced_iff (by omega)

theorem EvenClassification.identification12 (h : EvenClassification) (hl : 6 ≤ m)
    {x y : Fin (2 * m) → ℂ} (hx : Optimal x) (ho : BoundaryOrder x)
    (hy : Optimal y) (hp : BoundaryOrder y) :
    leaves x = leaves y ↔ SameDistances x y := by
  obtain ⟨_, d, _⟩ := h.normalized12 hl
  exact d.leaves_iff_distances (by omega) hx ho hy hp

end Word

open Word

variable {n : ℕ} {x : Fin n → ℂ}

theorem Optimal.even_contacts12 (hx : Optimal x) (h : Descriptions16_32)
    (hn : 12 ≤ n) (he : Even n) : LargeContacts x := by
  rcases le_or_gt n 14 with hu | hu
  · obtain ⟨_, d⟩ := orbit12_14 hn hu he
    exact d.contacts hx
  obtain ⟨m, hm⟩ := he
  exact hx.even_contacts16 h (by omega) ⟨m, hm⟩

theorem Optimal.spaced_leaves12 (hx : Optimal x) (h : Descriptions16_32)
    (hn : 12 ≤ n) (he : Even n) (ho : BoundaryOrder x) :
    ∃ t : Fin n, ∀ i : Fin n, (∃! j, ‖x (i + t) - x j‖ = 2) ↔
      i.val = 0 ∨ i.val = (n + 1) / 3 ∨ i.val = (2 * n + 1) / 3 := by
  by_cases hl : 16 ≤ n
  · exact hx.spaced_leaves16 h hl he ho
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  subst n
  have : NeZero m := ⟨by omega⟩
  obtain ⟨_, d, _⟩ := unique12_14 (by omega : 6 ≤ m) (by omega)
  obtain ⟨t, ht⟩ := (d.selects (by omega)).spaced (by omega) (d.noLong (by omega)) ho hx
  refine ⟨t, fun i => ?_⟩
  rw [← mem_leaves, ht]
  unfold width
  omega

end Erdos1045
