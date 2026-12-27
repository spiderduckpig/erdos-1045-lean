module

public import Diameter.MatrixLoser24Proof
public import Diameter.MatrixLoser24Group0
public import Diameter.MatrixLoser24Group1
public import Diameter.MatrixLoser24Group2
import Diameter.BuildAfterMatrixRoot110

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser24

open Secant.Order24 (tau delta losing priceL priceK)

theorem checked {code : ℕ} (hc : code ∈ losing) : good code = true ∧ test code 0 49 = true := by
  simp only [losing, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨good112, checked112⟩
  · exact ⟨good232, checked232⟩
  · exact ⟨good56, checked56⟩
  · exact ⟨good184, checked184⟩
  · exact ⟨good176, checked176⟩
  · exact ⟨good96, checked96⟩
  · exact ⟨good104, checked104⟩
  · exact ⟨good48, checked48⟩

theorem negative {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 12 code))) - t ≤ (gap code : ℝ)) :
    NegDef (Secant.losingMatrix (Filters.word 12 code) (Secant.reference (Filters.word 12 code))
      (priceL code) (priceK code) (lam code) t tau delta) :=
  negative_of_test hc ht (checked hc).1 (checked hc).2

end Erdos1045.SecantMatrix.Loser24
