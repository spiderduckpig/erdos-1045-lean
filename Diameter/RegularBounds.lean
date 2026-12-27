module

public import Diameter.Defs
public import Diameter.Base
public import Diameter.Regular

/-!
# The regular-polygon lower bounds

For every order the unit polygon gives the baseline. For odd orders the
diameter constraint allows the larger circumradius sec(π/(2n)).
-/

@[expose] public section

noncomputable section

namespace Erdos1045

open scoped Real

variable {n : ℕ}

theorem pow_self_le_M (n : ℕ) : (n : ℝ) ^ n ≤ M n := by
  rw [← Δ_regular]
  exact Δ_le_M (regular_feasible n)

theorem oddRegular_le_M (hn : 3 ≤ n) (ho : Odd n) :
    Real.cos (π / (2 * n)) ^ (-((n : ℝ) * (n - 1))) * (n : ℝ) ^ n ≤ M n := by
  rw [← Δ_oddRegular hn]
  exact Δ_le_M (oddRegular_feasible hn ho)

theorem oddRegular_optimal_of_upper (hn : 3 ≤ n) (ho : Odd n)
    (hu : M n ≤ Real.cos (π / (2 * n)) ^ (-((n : ℝ) * (n - 1))) * (n : ℝ) ^ n) :
    Optimal (oddRegular n) := by
  refine ⟨oddRegular_feasible hn ho, (Δ_le_M (oddRegular_feasible hn ho)).antisymm ?_⟩
  rw [Δ_oddRegular hn]
  exact hu

theorem regularDiameter_pos (hn : 2 ≤ n) : 0 < regularDiameter n := by
  rcases Nat.even_or_odd n with he | ho
  · rw [regularDiameter_even (by omega) he]
    exact zero_lt_two
  · rw [regularDiameter_odd ho]
    exact mul_pos zero_lt_two (regular_cos_pos hn)

/-- The largest allowed scaling factor is determined by any one of the longest chords. -/
theorem feasible_scaled_regular_iff (hn : 2 ≤ n) (c : ℂ) :
    Feasible (fun i => c * regular n i) ↔ ‖c‖ ≤ 2 / regularDiameter n := by
  rw [le_div_iff₀ (regularDiameter_pos hn)]
  constructor
  · intro h
    let i : Fin n := ⟨0, by omega⟩
    obtain ⟨j, hj⟩ := regularDiameter_attained i
    have hij := h i j
    rw [← mul_sub, norm_mul, hj] at hij
    exact hij
  · intro h i j
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_regular_sub_le i j) (norm_nonneg c)).trans h

/-- Translations, rotations and relabellings do not affect the sharp regular value. -/
theorem regular_similarity_product (c b : ℂ) (σ : Equiv.Perm (Fin n)) :
    Δ (fun i => c * regular n (σ i) + b) = ‖c‖ ^ (n * (n - 1)) * (n : ℝ) ^ n := by
  rw [Δ_add]
  exact (Δ_comp_perm (fun i => c * regular n i) σ).trans (Δ_scaled_regular n c)

theorem feasible_regular_similarity_iff (hn : 2 ≤ n) (c b : ℂ) (σ : Equiv.Perm (Fin n)) :
    Feasible (fun i => c * regular n (σ i) + b) ↔ ‖c‖ ≤ 2 / regularDiameter n := by
  rw [← feasible_scaled_regular_iff hn]
  constructor
  · intro h i j
    simpa only [Equiv.apply_symm_apply, add_sub_add_right_eq_sub] using h (σ.symm i) (σ.symm j)
  · intro h i j
    simpa only [add_sub_add_right_eq_sub] using h (σ i) (σ j)

/-- A sharp value for the maximum over all similarities of the regular polygon. -/
theorem isGreatest_regular_products (hn : 2 ≤ n) :
    IsGreatest {d : ℝ | ∃ (c b : ℂ) (σ : Equiv.Perm (Fin n)),
      Feasible (fun i => c * regular n (σ i) + b) ∧
      Δ (fun i => c * regular n (σ i) + b) = d}
      ((2 / regularDiameter n) ^ (n * (n - 1)) * (n : ℝ) ^ n) := by
  constructor
  · refine ⟨((2 / regularDiameter n : ℝ) : ℂ), 0, Equiv.refl _, ?_, ?_⟩
    · rw [feasible_regular_similarity_iff hn, Complex.norm_of_nonneg
        (div_nonneg zero_le_two (regularDiameter_pos hn).le)]
    · rw [regular_similarity_product, Complex.norm_of_nonneg
        (div_nonneg zero_le_two (regularDiameter_pos hn).le)]
  · rintro _ ⟨c, b, σ, hf, rfl⟩
    rw [regular_similarity_product]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ((feasible_regular_similarity_iff hn c b σ).mp hf) _)
      (by positivity)

end Erdos1045
