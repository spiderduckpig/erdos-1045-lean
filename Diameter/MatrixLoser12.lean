module

public import Diameter.MatrixLoser12Proof
public import Diameter.MatrixLoser12Group0
public import Diameter.MatrixLoser12Group1
import Diameter.BuildAfterMatrixRoot78

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser12

open Secant.Order12 (tau delta losing priceL priceK)

theorem checked {code : ℕ} (hc : code ∈ losing) : good code = true ∧ test code 0 25 = true := by
  simp only [losing, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨good0, checked0⟩
  · exact ⟨good2, checked2⟩
  · exact ⟨good4, checked4⟩
  · exact ⟨good10, checked10⟩

theorem negative {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 6 code))) - t ≤ (gap code : ℝ)) :
    NegDef (Secant.losingMatrix (Filters.word 6 code) (Secant.reference (Filters.word 6 code))
      (priceL code) (priceK code) (lam code) t tau delta) :=
  negative_of_test hc ht (checked hc).1 (checked hc).2

end Erdos1045.SecantMatrix.Loser12
