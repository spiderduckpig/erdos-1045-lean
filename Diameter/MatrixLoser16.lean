module

public import Diameter.MatrixLoser16A
public import Diameter.MatrixLoser16B
public import Diameter.MatrixLoser16Word20
import Diameter.BuildAfterStationarySelected24

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser16

open Secant.Order16 (tau delta losing)

theorem checked {code : ℕ} (hc : code ∈ losing) : directRows code 0 33 = true := by
  simp only [losing, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked12
  · exact checked44
  · exact checked20
  · exact checked36
  · exact checked42
  · exact checked8
  · exact checked18
  · exact checked10
  · exact checked4
  · exact checked2
  · exact checked0

/-- Every noncanonical representative at order sixteen admits a strictly
negative affine comparison matrix at any target satisfying the gap bound. -/
theorem negative {code : ℕ} (hc : code ∈ losing) {t : ℝ}
    (ht : Real.log (Δ (Secant.reference (Filters.word 8 code))) - t ≤ (gap code : ℝ)) :
    NegDef (Secant.losingMatrix (Filters.word 8 code) (Secant.reference (Filters.word 8 code))
      (L code) (K code) (lam code) t tau delta) :=
  negative_of_direct hc ht (checked hc)

end Erdos1045.SecantMatrix.Loser16
