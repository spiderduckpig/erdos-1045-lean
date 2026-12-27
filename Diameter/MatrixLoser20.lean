module

public import Diameter.MatrixLoser20Proof
public import Diameter.MatrixLoser20Group0
public import Diameter.MatrixLoser20Group1
public import Diameter.MatrixLoser20Group2
public import Diameter.MatrixLoser20Group3
public import Diameter.MatrixLoser20Group4
public import Diameter.MatrixLoser20Group5
public import Diameter.MatrixLoser20Group6
public import Diameter.MatrixLoser20Group7
public import Diameter.MatrixLoser20Group8
public import Diameter.MatrixLoser20Group9
public import Diameter.MatrixLoser20Group10
import Diameter.BuildAfterStationarySelected102

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser20

open Secant.Order20 (tau delta losing priceL priceK)

theorem checked {code : ℕ} (hc : code ∈ losing) : good code = true ∧ test code 0 41 = true := by
  simp only [losing, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨good48, checked48⟩
  · exact ⟨good88, checked88⟩
  · exact ⟨good24, checked24⟩
  · exact ⟨good52, checked52⟩
  · exact ⟨good100, checked100⟩
  · exact ⟨good92, checked92⟩
  · exact ⟨good204, checked204⟩
  · exact ⟨good44, checked44⟩
  · exact ⟨good40, checked40⟩
  · exact ⟨good76, checked76⟩
  · exact ⟨good178, checked178⟩
  · exact ⟨good172, checked172⟩
  · exact ⟨good84, checked84⟩
  · exact ⟨good72, checked72⟩
  · exact ⟨good148, checked148⟩
  · exact ⟨good82, checked82⟩
  · exact ⟨good12, checked12⟩
  · exact ⟨good36, checked36⟩
  · exact ⟨good20, checked20⟩
  · exact ⟨good68, checked68⟩
  · exact ⟨good170, checked170⟩
  · exact ⟨good146, checked146⟩
  · exact ⟨good16, checked16⟩
  · exact ⟨good74, checked74⟩
  · exact ⟨good42, checked42⟩
  · exact ⟨good38, checked38⟩
  · exact ⟨good34, checked34⟩
  · exact ⟨good8, checked8⟩
  · exact ⟨good18, checked18⟩
  · exact ⟨good10, checked10⟩
  · exact ⟨good4, checked4⟩
  · exact ⟨good2, checked2⟩
  · exact ⟨good0, checked0⟩

theorem negative {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 10 code))) - t ≤ (gap code : ℝ)) :
    NegDef (Secant.losingMatrix (Filters.word 10 code) (Secant.reference (Filters.word 10 code))
      (priceL code) (priceK code) (lam code) t tau delta) :=
  negative_of_test hc ht (checked hc).1 (checked hc).2

end Erdos1045.SecantMatrix.Loser20
