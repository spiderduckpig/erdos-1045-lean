module

public import Diameter.MatrixLoser14Proof
public import Diameter.MatrixLoser14Group0
public import Diameter.MatrixLoser14Group1
public import Diameter.MatrixLoser14Group2
import Diameter.BuildAfterMatrixRoot80

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser14

open Secant.Order14 (tau delta losing priceL priceK)

theorem checked {code : ℕ} (hc : code ∈ losing) : good code = true ∧ test code 0 29 = true := by
  simp only [losing, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨good0, checked0⟩
  · exact ⟨good2, checked2⟩
  · exact ⟨good4, checked4⟩
  · exact ⟨good8, checked8⟩
  · exact ⟨good10, checked10⟩
  · exact ⟨good18, checked18⟩
  · exact ⟨good20, checked20⟩
  · exact ⟨good42, checked42⟩

theorem negative {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 7 code))) - t ≤ (gap code : ℝ)) :
    NegDef (Secant.losingMatrix (Filters.word 7 code) (Secant.reference (Filters.word 7 code))
      (priceL code) (priceK code) (lam code) t tau delta) :=
  negative_of_test hc ht (checked hc).1 (checked hc).2

end Erdos1045.SecantMatrix.Loser14
