module

public import Diameter.Decode
public import Diameter.AlgebraSize

/-!
# Ordered product of distances for diameter two

The answer depends only on finite sets of univariate roots, rational
operations and comparisons. The same construction returns optimal
configurations. For each coordinate it tests at most the square of the
univariate degree bound in candidate extensions.
-/

@[expose] public section
noncomputable section

namespace Erdos1045

def erdos_1045.answer (n : ℕ) : ℝ := Decode.answer n

theorem erdos_1045 (n : ℕ) : M n = erdos_1045.answer n :=
  Decode.value n

theorem answer_attained (n : ℕ) :
    ∃ z : Fin n → ℂ, (∀ i j, ‖z i - z j‖ ≤ 2) ∧ Δ z = erdos_1045.answer n := by
  obtain ⟨z, hz⟩ := exists_optimal n
  exact ⟨z, hz.1, hz.2.trans (erdos_1045 n)⟩

theorem answer_upper {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i j, ‖z i - z j‖ ≤ 2) :
    Δ z ≤ erdos_1045.answer n :=
  (Δ_le_M hz).trans_eq (erdos_1045 n)

namespace Decode
open MvPolynomial

theorem Reader.form_degree {ι : Type} [Fintype ι] (R : Reader ι) (is : List ι) :
    (R.form is).totalDegree ≤ 1 := by
  induction is with
  | nil => simp [Reader.form]
  | cons i is ih =>
    rw [Reader.form]
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · simpa using ih
    simp

/-- Bounds for all the queries and all the candidate lists in the procedure.
Sizes refer to cardinalities and degrees, without any bit-cost assertion. -/
theorem sizes (n : ℕ) :
    (positions n).length = 2 * n + 1 ∧
    (∀ p : Penalty.Poly n, p.totalDegree ≤ 1 →
      (reader n).pol p = (Barrier.matrix p).det.trailingCoeff ∧
      Fintype.card (Barrier.indices p) ≤ (2*n+2)^(6*n+6) ∧
      ((reader n).pol p).natDegree ≤ degreeBound n) ∧
    (∀ is, ((reader n).form is).totalDegree ≤ 1 ∧
      ((reader n).partials is).card ≤ degreeBound n) ∧
    (∀ i is, ((rootsOf ((reader n).pol (X i))) ×ˢ
      (reader n).partials is).card ≤ (degreeBound n)^2) ∧
    (accepted n).card ≤ degreeBound n := by
  have h := reader_bound n
  exact ⟨positions_length n, fun p hp =>
    ⟨Barrier.readout_eq p, Barrier.card_indices_linear p hp, h.2 p⟩,
    fun is => ⟨(reader n).form_degree is, (reader n).card_partials h is⟩,
    (reader n).card_extensions h, accepted_card n⟩

end Decode
end Erdos1045
