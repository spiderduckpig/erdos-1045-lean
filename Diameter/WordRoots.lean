module

public import Diameter.WordRange
public import Diameter.StationaryCenter

/-!
# Isolated stationary states and values at consecutive even orders

The equations in the prescribed box determine the full state, including
its multipliers. The optimizer statement for the vertices then identifies
the product at this root with the global maximum.
-/

@[expose] public section

namespace Erdos1045.Word

open Stationary

/-- Each comparison supplies a selected stationary root and describes
its vertices as the maximizing polygon. -/
structure Roots16_32 : Prop where
  n16 : Secant.Classified 8
  n18 : Secant.Classified 9
  n20 : Secant.Classified 10
  n22 : Secant.Classified 11
  n24 : Secant.Classified 12
  n26 : Secant.Classified 13
  n28 : Secant.Classified 14
  n30 : Secant.Classified 15
  n32 : Secant.Classified 16

variable {m k : ℕ} [NeZero m]

/-- The equations used to recover a state from an integer center. -/
def AtCenter (m : ℕ) [NeZero m] (c : Grid.Input (2 * m)) (y : State (2 * m)) : Prop :=
  y ∈ Metric.closedBall (Grid.decode c) radius ∧
    kkt (endpoints (canonical m)) (regular (2 * m)) y = 0

/-- Global optimality of the selected polygon transfers to every
stationary solution in its prescribed box. -/
theorem Description.isolated {r : Selected m} (d : Description (m := m) (points r.root)) :
    (∃! y, AtCenter m r.center y) ∧
      ∀ y, AtCenter m r.center y → Description (m := m) (points y) ∧
        M (2 * m) = ∏ i, ∏ j ∈ Finset.Iio i, ‖points y i - points y j‖ ^ 2 := by
  refine ⟨⟨r.root, ⟨r.mem_of_center rfl, r.stationary⟩,
    fun y hy => r.unique y hy.1 hy.2⟩, fun y hy => ?_⟩
  rw [r.unique y hy.1 hy.2]
  exact ⟨d, d.value.trans (Secant.Δ_eq_prod _)⟩

namespace Roots16_32

theorem classified (h : Roots16_32) (hl : 8 ≤ m) (hu : m ≤ 16) :
    Secant.Classified m := by
  interval_cases m
  · exact h.n16
  · exact h.n18
  · exact h.n20
  · exact h.n22
  · exact h.n24
  · exact h.n26
  · exact h.n28
  · exact h.n30
  · exact h.n32

theorem descriptions (h : Roots16_32) : Descriptions16_32 := by
  have hs : ∀ (a : ℕ) [NeZero a], Secant.Classified a →
      ∃ z : Fin (2 * a) → ℂ, Description z := by
    rintro a _ ⟨r, d⟩
    exact ⟨_, d⟩
  exact ⟨hs 8 h.n16, hs 9 h.n18, hs 10 h.n20, hs 11 h.n22, hs 12 h.n24,
    hs 13 h.n26, hs 14 h.n28, hs 15 h.n30, hs 16 h.n32⟩

theorem classified_through (h : Roots16_32) (ht : Secant.Through k)
    (hl : 8 ≤ m) (hu : m ≤ k) : Secant.Classified m := by
  rcases le_or_gt m 16 with hm | hm
  · exact h.classified hl hm
  · exact ht m hm hu

/-- The stationary state of the canonical optimum is unique, even if
different centers are used to isolate it. -/
theorem unique_state_through (h : Roots16_32) (ht : Secant.Through k)
    (hl : 8 ≤ m) (hu : m ≤ k) :
    ∃! y : State (2 * m), kkt (endpoints (canonical m)) (regular (2 * m)) y = 0 ∧
      Optimal (points y) ∧ Realization (canonical m) (points y) := by
  obtain ⟨r, d⟩ := h.classified_through ht hl hu
  refine ⟨r.root, ⟨r.stationary, d.optimal, d.realization⟩, fun y hy => ?_⟩
  exact r.unique_multipliers y hy.1
    (d.unique_word (by omega) hy.2.1 hy.2.2 d.optimal d.realization)

/-- The local equations alone determine the candidate inside the given
box. Every solution in the box gives the exact global value. -/
theorem isolated_through (h : Roots16_32) (ht : Secant.Through k)
    (hl : 8 ≤ m) (hu : m ≤ k) :
    ∃ c : Grid.Input (2 * m), (∃! y, AtCenter m c y) ∧
      ∀ y, AtCenter m c y → Description (m := m) (points y) ∧
        M (2 * m) = ∏ i, ∏ j ∈ Finset.Iio i, ‖points y i - points y j‖ ^ 2 := by
  obtain ⟨r, d⟩ := h.classified_through ht hl hu
  exact ⟨r.center, d.isolated (r := r)⟩

theorem log_bounds_through {n : ℕ} (h : Roots16_32) (ht : Secant.Through k)
    (hl : 16 ≤ n) (hu : n ≤ 2 * k) (he : Even n) :
    (GridTrial.target n : ℝ) < Real.log (M n / (n : ℝ)^n) ∧
    Real.log (M n / (n : ℝ)^n) < (GridTrial.target n : ℝ) + 1/10^20 := by
  obtain ⟨a, ha⟩ := he
  rw [← two_mul] at ha
  subst n
  have : NeZero a := ⟨by omega⟩
  obtain ⟨r, d⟩ := h.classified_through ht (by omega : 8 ≤ a) (by omega)
  rw [d.value]
  exact r.log_bounds

end Roots16_32

end Erdos1045.Word
