module

public import Diameter.Bracket
public import Diameter.BaseGrid
public import Diameter.Exact

/-!
# Exact algebraic specification at every order

Compute the polynomial of the perturbed constraint system from n.
For each k enumerate the finite rational grid and keep the distinct real
roots in the rational bracket. The first singleton supplies the answer.

This procedure has no efficiency guarantee. It determines the maximum
value and leaves the shape of the optimizing point sets to separate results.
-/

@[expose] public section
noncomputable section

namespace Erdos1045

theorem grid_valid (n : ℕ) : ValidBrackets n (gridLower n) (gridError n) where
  low := gridLower_le_M n
  high := M_le_gridLower_add n
  fine _ h := exists_gridError_lt n h

/-- The search terminates and the prescribed interval contains exactly one
distinct real root, with no restriction on its multiplicity. -/
theorem grid_stopping (n : ℕ) :
    let k := bracketIndex n (gridLower n) (gridError n)
    Selector.candidates (valuePoly n) (gridLower n k) (gridLower n k + gridError n k) = {M n} ∧
    ∀ i < k, ¬ Selector.found (valuePoly n) (gridLower n)
      (fun j => gridLower n j + gridError n j) i :=
  (grid_valid n).unique_root

theorem grid_recovery (n : ℕ) : M n = bracketAnswer n (gridLower n) (gridError n) :=
  (grid_valid n).equation

end Erdos1045
