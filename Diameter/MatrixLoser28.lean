module

public import Diameter.MatrixLoser28Proof
public import Diameter.MatrixLoser28Group0
import Diameter.BuildAfterSecantFinal18

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser28

open Secant.Order28 (tau delta losing priceL priceK)

theorem checked {code : ℕ} (hc : code ∈ losing) : good code = true ∧ test code 0 57 = true := by
  simp only [losing, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨good240, checked240⟩
  · exact ⟨good224, checked224⟩
  · exact ⟨good752, checked752⟩

theorem negative {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 14 code))) - t ≤ (gap code : ℝ)) :
    NegDef (Secant.losingMatrix (Filters.word 14 code) (Secant.reference (Filters.word 14 code))
      (priceL code) (priceK code) (lam code) t tau delta) :=
  negative_of_test hc ht (checked hc).1 (checked hc).2

end Erdos1045.SecantMatrix.Loser28
