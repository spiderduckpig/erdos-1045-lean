module

public import Solution
public import Diameter.OddSolution

@[expose] public section
noncomputable section

namespace Erdos1045

/-- Equality holds precisely for similarities of the unit regular polygon
with the prescribed radius, up to reindexing. -/
theorem optimal_iff_vertices {n : ℕ} {z : Fin n → ℂ} (hn : 3 ≤ n) (hodd : Odd n) :
    Optimal z ↔ ∃ (u v : ℂ) (σ : Equiv.Perm (Fin n)), ‖u‖ = 1 ∧
      ∀ i, z i = u * (Complex.ofReal ((Real.cos (Real.pi / (2 * n)))⁻¹) *
        (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (σ i).val) + v :=
  optimal_iff_oddRegular hn hodd

end Erdos1045
