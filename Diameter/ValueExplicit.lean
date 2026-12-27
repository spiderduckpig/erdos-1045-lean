module

public import Diameter.Gap
public import Diameter.Value
public import Diameter.AlgebraCanonical

/-!
# One prescribed rational interval for the maximum

The determinant is fixed canonically. A second rational polynomial for
the reciprocals of nonzero root differences gives an a priori precision.
It suffices to enumerate one grid and to isolate the unique distinct
real root of the first polynomial in the resulting interval.
-/

@[expose] public section
noncomputable section

namespace Erdos1045

open Polynomial Selector

def resolution (n : ℕ) (p : Polynomial ℚ) (hp : p ≠ 0) : ℕ :=
  gridPrecision n (Gap.separation p hp)

theorem grid_isolates {n : ℕ} {p : Polynomial ℚ} (hp : p ≠ 0)
    (hm : aeval (M n) p = 0) {k : ℕ} (hk : resolution n p hp ≤ k) :
    candidates p (gridLower n k) (gridLower n k + gridError n k) = {M n} := by
  obtain ⟨hl,hu⟩ := (grid_valid n).enclosure k
  have hw : (gridError n k : ℝ) < (Gap.separation p hp : ℝ) := by
    exact_mod_cast gridError_lt_precision n (Gap.separation_pos p hp) hk
  ext y
  rw [Finset.mem_singleton, mem_candidates]
  constructor
  · rintro ⟨⟨_,hy⟩,h₁,h₂⟩
    by_contra hn
    apply (Gap.separated hp hy hm hn).not_ge
    rw [Rat.cast_add] at hu h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro rfl
    exact ⟨⟨hp,hm⟩,hl,hu⟩

def mesh (n : ℕ) : ℕ := resolution n _ (canonicalValuePoly_ne_zero n)

def answerRoots (n : ℕ) : Finset ℝ :=
  candidates (canonicalValuePoly n) (gridLower n (mesh n))
    (gridLower n (mesh n) + gridError n (mesh n))

def explicitValue (n : ℕ) : ℝ := ∑ x ∈ answerRoots n, x

theorem answerRoots_eq (n : ℕ) : answerRoots n = {M n} :=
  grid_isolates (canonicalValuePoly_ne_zero n) (canonicalValuePoly_aeval n) le_rfl

theorem M_eq_explicitValue (n : ℕ) : M n = explicitValue n := by
  rw [explicitValue, answerRoots_eq, Finset.sum_singleton]

theorem explicitValue_spec (n : ℕ) :
    (∃ z : Fin n → ℂ, Feasible z ∧ Δ z = explicitValue n) ∧
    ∀ z : Fin n → ℂ, Feasible z → Δ z ≤ explicitValue n := by
  obtain ⟨z,hz⟩ := exists_optimal n
  rw [← M_eq_explicitValue]
  exact ⟨⟨z,hz⟩,fun _ h => Δ_le_M h⟩

end Erdos1045
