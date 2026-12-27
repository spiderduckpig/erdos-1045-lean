module

public import Diameter.MatrixLoser22Proof
public import Diameter.MatrixLoser22Group0
public import Diameter.MatrixLoser22Group1
public import Diameter.MatrixLoser22Group2
public import Diameter.MatrixLoser22Group3
public import Diameter.MatrixLoser22Group4
import Diameter.BuildAfterMatrixRoot106Mid

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser22

open Secant.Order22 (tau delta losing priceL priceK)

theorem checked {code : ℕ} (hc : code ∈ losing) : good code = true ∧ test code 0 45 = true := by
  simp only [losing, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨good56, checked56⟩
  · exact ⟨good184, checked184⟩
  · exact ⟨good104, checked104⟩
  · exact ⟨good216, checked216⟩
  · exact ⟨good48, checked48⟩
  · exact ⟨good88, checked88⟩
  · exact ⟨good92, checked92⟩
  · exact ⟨good52, checked52⟩
  · exact ⟨good24, checked24⟩
  · exact ⟨good80, checked80⟩
  · exact ⟨good40, checked40⟩
  · exact ⟨good32, checked32⟩
  · exact ⟨good12, checked12⟩
  · exact ⟨good16, checked16⟩

theorem negative {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 11 code))) - t ≤ (gap code : ℝ)) :
    NegDef (Secant.losingMatrix (Filters.word 11 code) (Secant.reference (Filters.word 11 code))
      (priceL code) (priceK code) (lam code) t tau delta) :=
  negative_of_test hc ht (checked hc).1 (checked hc).2

end Erdos1045.SecantMatrix.Loser22
