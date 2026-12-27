module

public import Diameter.Defs

/-!
# Diameter-two distance products

The two equalities below test the definitions against the ordered product
and supremum from Erdős Problem 1045 in Formal Conjectures.
-/

@[expose] public section
namespace Erdos1045

theorem ordered_product_test {n : ℕ} (z : Fin n → ℂ) :
    Δ z = ∏ i, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ := rfl

theorem supremum_test (n : ℕ) :
    M n = sSup {d | ∃ z : Fin n → ℂ, (∀ i j, ‖z i - z j‖ ≤ 2) ∧ Δ z = d} := rfl

end Erdos1045
