module

public import Diameter.Defs
public import Diameter.SecantCheck14

/-!
# Price tests for the 8 remaining half-word representatives
-/

@[expose] public section

namespace Erdos1045.Secant.Order14

def losing : List ℕ := [0, 2, 4, 8, 10, 18, 20, 42]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem checked_losing : losing.all check = true := by decide +kernel

theorem checked_of_mem {code : ℕ} (hc : code ∈ losing) : check code = true :=
  List.all_eq_true.mp checked_losing code hc

end Erdos1045.Secant.Order14
