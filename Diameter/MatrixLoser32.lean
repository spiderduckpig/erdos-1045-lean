module

public import Diameter.MatrixLoser32Proof
public import Diameter.MatrixLoser32Group0
import Diameter.BuildAfterMatrixRoot126Mid

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser32

open Secant.Order32 (tau delta losing priceL priceK)

theorem checked {code : ℕ} (hc : code ∈ losing) : good code = true ∧ test code 0 65 = true := by
  simp only [losing, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨good960, checked960⟩
  · exact ⟨good480, checked480⟩

theorem negative {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 16 code))) - t ≤ (gap code : ℝ)) :
    NegDef (Secant.losingMatrix (Filters.word 16 code) (Secant.reference (Filters.word 16 code))
      (priceL code) (priceK code) (lam code) t tau delta) :=
  negative_of_test hc ht (checked hc).1 (checked hc).2

end Erdos1045.SecantMatrix.Loser32
