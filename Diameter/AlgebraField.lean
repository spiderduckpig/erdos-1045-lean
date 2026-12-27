module

public import Diameter.AlgebraPiecewise
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# A single number field for a recovered tuple

Individual degree bounds alone would allow multiplicative growth of the
degree of a compositum. Here polynomial observables satisfy the same bound.
Applying this to a primitive element bounds the full field by that degree.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Elimination

open MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- Every observable obeys one common degree bound. -/
theorem field_of_observables (x : σ → ℝ) (B : ℕ)
    (h : ∀ p : MvPolynomial σ ℚ, ∃ q : Polynomial ℚ, q ≠ 0 ∧
      Polynomial.aeval (aeval x p) q = 0 ∧ q.natDegree ≤ B) :
    ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧
      Module.finrank ℚ K ≤ B ∧ ∀ i, x i ∈ K := by
  have hx : ∀ y ∈ Set.range x, IsAlgebraic ℚ y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨q, hq, h0, _⟩ := h (X i)
    exact ⟨q, hq, by simpa only [aeval_X] using h0⟩
  let K := IntermediateField.adjoin ℚ (Set.range x)
  let _ : Finite (Set.range x) := (Set.finite_range x).to_subtype
  let _ : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun y hy => (hx y hy).isIntegral
  refine ⟨K, inferInstance, ?_, fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have hmem : K.val α ∈ (aeval x : MvPolynomial σ ℚ →ₐ[ℚ] ℝ).range := by
    rw [aeval_range, ← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic hx]
    exact α.property
  obtain ⟨p, hp⟩ := hmem
  obtain ⟨q, hq, h0, hd⟩ := h p
  change aeval x p = K.val α at hp
  rw [hp] at h0
  rw [← (Field.primitive_element_iff_minpoly_natDegree_eq ℚ α).mp hα,
    ← minpoly.algHom_eq K.val K.val.injective α]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _ h0) hq).trans hd

variable [DecidableEq σ]

theorem fixedPoly_field {x : σ → ℝ} {g : MvPolynomial σ ℚ} {v : σ} {D : ℕ}
    (h : ∀ p : MvPolynomial σ ℚ, Polynomial.aeval (aeval x p) (fixedPoly g v D p) = 0) :
    ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧
      Module.finrank ℚ K ≤ D ^ Fintype.card σ ∧ ∀ i, x i ∈ K :=
  field_of_observables _ _ fun p =>
    ⟨_, fixedPoly_ne_zero g v D p, h p, fixedPoly_degree g v D p⟩

theorem recoveryPoly_field {x : σ → ℝ} {g : MvPolynomial σ ℚ} {v : σ}
    (h : ∀ p : MvPolynomial σ ℚ, Polynomial.aeval (aeval x p) (recoveryPoly g v p) = 0) :
    ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧
      Module.finrank ℚ K ≤ exponent g ^ Fintype.card σ ∧ ∀ i, x i ∈ K :=
  fixedPoly_field (g := g) (v := v) h

end Erdos1045.Elimination
