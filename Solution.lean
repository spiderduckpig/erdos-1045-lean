module

public import Challenge
public import Diameter.Exact
public import Diameter.ValueExplicit
public import Diameter.AlgebraPenaltyField

@[expose] public section

namespace Erdos1045

/-- The value problem with both original definitions expanded. -/
theorem distance_product_value (n : ℕ) :
    sSup {d | ∃ z : Fin n → ℂ, (∀ i j, ‖z i - z j‖ ≤ 2) ∧
      (∏ i, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖) = d} = erdos_1045.answer n :=
  erdos_1045 n

end Erdos1045
