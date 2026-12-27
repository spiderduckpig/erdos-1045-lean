module

public import Diameter.MatrixLoser26Proof
public import Diameter.MatrixLoser26Group0
public import Diameter.MatrixLoser26Group1

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser26

open Secant.Order26 (tau delta losing priceL priceK)

theorem checked {code : ℕ} (hc : code ∈ losing) : good code = true ∧ test code 0 53 = true := by
  simp only [losing, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨good224, checked224⟩
  · exact ⟨good112, checked112⟩
  · exact ⟨good368, checked368⟩
  · exact ⟨good232, checked232⟩

theorem negative {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 13 code))) - t ≤ (gap code : ℝ)) :
    NegDef (Secant.losingMatrix (Filters.word 13 code) (Secant.reference (Filters.word 13 code))
      (priceL code) (priceK code) (lam code) t tau delta) :=
  negative_of_test hc ht (checked hc).1 (checked hc).2

end Erdos1045.SecantMatrix.Loser26
