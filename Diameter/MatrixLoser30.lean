module

public import Diameter.MatrixLoser30Proof
public import Diameter.MatrixLoser30Group0
import Diameter.BuildAfterMatrixRoot122

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser30

open Secant.Order30 (tau delta losing priceL priceK)

theorem checked {code : ℕ} (hc : code ∈ losing) : good code = true ∧ test code 0 61 = true := by
  simp only [losing, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨good480, checked480⟩
  · exact ⟨good240, checked240⟩

theorem negative {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 15 code))) - t ≤ (gap code : ℝ)) :
    NegDef (Secant.losingMatrix (Filters.word 15 code) (Secant.reference (Filters.word 15 code))
      (priceL code) (priceK code) (lam code) t tau delta) :=
  negative_of_test hc ht (checked hc).1 (checked hc).2

end Erdos1045.SecantMatrix.Loser30
