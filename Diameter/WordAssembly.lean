module

public import Diameter.WordRoots

/-!
# Even orders from sixteen onward

The finite range includes an isolating system of equations and a
two-sided bound on the logarithm of the maximum. At every order the
canonical polygon is unique in the fixed gauge. The three leaf labels
determine its entire distance matrix in any boundary enumeration.
-/

@[expose] public section

namespace Erdos1045.Word

open Stationary

/-- Geometric classification and finite stationary value formulas. -/
structure EvenClassification : Prop where
  normalized : ∀ (m : ℕ) [NeZero m], 8 ≤ m →
    ∃! z : Fin (2 * m) → ℂ, Description z
  orbit : ∀ (n : ℕ), 16 ≤ n → Even n →
    ∃ z : Fin n → ℂ, LargeOrbit z
  signs : ∀ (m : ℕ) [NeZero m], 8 ≤ m → ∀ s : Fin (2 * m) → Bool,
    Balanced s ↔ ∃! x, Optimal x ∧ Realization s x
  identification : ∀ (m : ℕ) [NeZero m], 8 ≤ m → ∀ x y : Fin (2 * m) → ℂ,
    Optimal x → BoundaryOrder x → Optimal y → BoundaryOrder y →
    (leaves x = leaves y ↔ SameDistances x y)
  stationary : ∀ (m : ℕ) [NeZero m], 8 ≤ m → m ≤ 63 →
    ∃! y : State (2 * m), kkt (endpoints (canonical m)) (regular (2 * m)) y = 0 ∧
      Optimal (points y) ∧ Realization (canonical m) (points y)
  isolated : ∀ (m : ℕ) [NeZero m], 8 ≤ m → m ≤ 63 →
    ∃ c : Grid.Input (2 * m), (∃! y, AtCenter m c y) ∧
      ∀ y, AtCenter m c y → Description (m := m) (points y) ∧
        M (2 * m) = ∏ i, ∏ j ∈ Finset.Iio i, ‖points y i - points y j‖ ^ 2
  bounds : ∀ (n : ℕ), 16 ≤ n → n ≤ 126 → Even n →
    (GridTrial.target n : ℝ) < Real.log (M n / (n : ℝ)^n) ∧
    Real.log (M n / (n : ℝ)^n) < (GridTrial.target n : ℝ) + 1/10^20

theorem Roots16_32.assemble (h : Roots16_32) (ht : Secant.Through 63) :
    EvenClassification where
  normalized := by
    intro m _ hl
    exact h.descriptions.unique_all ht hl
  orbit n hl he := h.descriptions.orbit_all ht hl he
  signs := by
    intro m _ hl s
    exact h.descriptions.balanced_iff_through ht hl (by omega) s
  identification := by
    intro m _ hl x y hx ho hy hp
    obtain ⟨_, d, _⟩ := h.descriptions.unique_all ht hl
    exact d.leaves_iff_distances (by omega) hx ho hy hp
  stationary := by
    intro m _ hl hu
    exact h.unique_state_through ht hl hu
  isolated := by
    intro m _ hl hu
    exact h.isolated_through ht hl hu
  bounds n hl hu he := h.log_bounds_through ht hl hu he

end Erdos1045.Word
