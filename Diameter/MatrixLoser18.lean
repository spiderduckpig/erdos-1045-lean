module

public import Diameter.MatrixLoser18Proof
public import Diameter.MatrixLoser18Group0
public import Diameter.MatrixLoser18Group1
public import Diameter.MatrixLoser18Group2
public import Diameter.MatrixLoser18Group3
public import Diameter.MatrixLoser18Group4
public import Diameter.MatrixLoser18Group5
public import Diameter.MatrixLoser18Group6
public import Diameter.MatrixLoser18Group7
import Diameter.BuildAfterStationarySelected90

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser18

open Secant.Order18 (tau delta losing priceL priceK)

theorem checked {code : ℕ} (hc : code ∈ losing) : good code = true ∧ test code 0 37 = true := by
  simp only [losing, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨good24, checked24⟩
  · exact ⟨good52, checked52⟩
  · exact ⟨good44, checked44⟩
  · exact ⟨good76, checked76⟩
  · exact ⟨good40, checked40⟩
  · exact ⟨good12, checked12⟩
  · exact ⟨good84, checked84⟩
  · exact ⟨good20, checked20⟩
  · exact ⟨good82, checked82⟩
  · exact ⟨good36, checked36⟩
  · exact ⟨good16, checked16⟩
  · exact ⟨good42, checked42⟩
  · exact ⟨good74, checked74⟩
  · exact ⟨good38, checked38⟩
  · exact ⟨good170, checked170⟩
  · exact ⟨good34, checked34⟩
  · exact ⟨good8, checked8⟩
  · exact ⟨good18, checked18⟩
  · exact ⟨good10, checked10⟩
  · exact ⟨good4, checked4⟩
  · exact ⟨good2, checked2⟩
  · exact ⟨good0, checked0⟩

theorem negative {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 9 code))) - t ≤ (gap code : ℝ)) :
    NegDef (Secant.losingMatrix (Filters.word 9 code) (Secant.reference (Filters.word 9 code))
      (priceL code) (priceK code) (lam code) t tau delta) :=
  negative_of_test hc ht (checked hc).1 (checked hc).2

end Erdos1045.SecantMatrix.Loser18
