module

public import Diameter.AlgebraField
public import Diameter.BasePenaltyValue

/-!
# Number field bound for the diameter product

One real number field of degree at most D^(2n+1) contains the maximum, all
coordinates of a single optimum, and all its squared distances. The number
of possible contact patterns does not enter this bound.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

open Penalty

/-- The degree of the maximum is bounded by that of a single active factor. -/
theorem M_minpoly_degree_le (n : ℕ) :
    (minpoly ℚ (M n)).natDegree ≤ D n ^ (2 * n + 1) := by
  obtain ⟨p, hp, h, hd⟩ := exists_value_polynomial n
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _ h) hp).trans hd

/-- One field suffices for the maximum and the entire configuration. -/
theorem exists_optimal_numberField (n : ℕ) :
    ∃ (z : Fin n → ℂ) (K : IntermediateField ℚ ℝ),
      Optimal z ∧ FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ D n ^ (2 * n + 1) ∧
      M n ∈ K ∧ (∀ i, (z i).re ∈ K ∧ (z i).im ∈ K) ∧
      ∀ i j, ‖z i - z j‖ ^ 2 ∈ K := by
  obtain ⟨x, _, hx, hv, _, hall⟩ := exists_recovery n
  obtain ⟨K, hfin, hdeg, hK⟩ := Elimination.fixedPoly_field hall
  rw [card_index] at hdeg
  have hp (i : Fin n) : (points x i).re ∈ K ∧ (points x i).im ∈ K :=
    ⟨hK (some (i, false)), hK (some (i, true))⟩
  refine ⟨points x, K, optimal_of_recovery hx hv, hfin, hdeg, hv ▸ hK none, hp, ?_⟩
  intro i j
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  have h₁ := K.sub_mem (hp i).1 (hp j).1
  have h₂ := K.sub_mem (hp i).2 (hp j).2
  exact K.add_mem (K.mul_mem h₁ h₁) (K.mul_mem h₂ h₂)

end Erdos1045
