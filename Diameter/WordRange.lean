module

public import Diameter.WordDescriptions
public import Diameter.WordIdentify
public import Diameter.SecantDispatch
public import Diameter.AlgebraFinal

/-!
# Classification over consecutive stationary orders and the large range

The middle range uses one stationary comparison per half-order through k.
The upper range uses uniqueness in the smooth contact chart.
-/

@[expose] public section

namespace Erdos1045.Word.Descriptions16_32

variable {m k : ℕ} [NeZero m]

theorem unique_through (h : Descriptions16_32) (ht : Secant.Through k)
    (hl : 8 ≤ m) (hu : m ≤ k ∨ 64 ≤ m) :
    ∃! z : Fin (2 * m) → ℂ, Description z := by
  rcases le_or_gt m 16 with hm | hm
  · exact h.unique hl hm
  rcases hu with hu | hu
  · obtain ⟨z, d⟩ := ht.description (by omega : 17 ≤ m) hu
    exact d.unique_description (by omega)
  · exact description_large (by omega)

theorem balanced_iff_through (h : Descriptions16_32) (ht : Secant.Through k)
    (hl : 8 ≤ m) (hu : m ≤ k ∨ 64 ≤ m) (s : Fin (2 * m) → Bool) :
    Balanced s ↔ ∃! x, Optimal x ∧ Realization s x := by
  obtain ⟨_, d, _⟩ := h.unique_through ht hl hu
  exact d.balanced_iff (by omega)

theorem orbit_through {n : ℕ} (h : Descriptions16_32) (ht : Secant.Through k)
    (hl : 16 ≤ n) (hu : n ≤ 2 * k ∨ 128 ≤ n) (he : Even n) :
    ∃ z : Fin n → ℂ, LargeOrbit z := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  subst n
  have : NeZero m := ⟨by omega⟩
  obtain ⟨z, d, _⟩ := h.unique_through ht (by omega : 8 ≤ m) (by omega)
  exact ⟨z, d.fullOrbit (by omega)⟩

theorem unique_all (h : Descriptions16_32) (ht : Secant.Through 63) (hl : 8 ≤ m) :
    ∃! z : Fin (2 * m) → ℂ, Description z :=
  h.unique_through ht hl (by omega)

theorem orbit_all {n : ℕ} (h : Descriptions16_32) (ht : Secant.Through 63)
    (hl : 16 ≤ n) (he : Even n) : ∃ z : Fin n → ℂ, LargeOrbit z := by
  obtain ⟨a, ha⟩ := he
  exact h.orbit_through ht hl (by omega) ⟨a, ha⟩

end Erdos1045.Word.Descriptions16_32
