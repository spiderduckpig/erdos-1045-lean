module

public import Diameter.Defs
public import Diameter.SecantCheck12

/-!
# Price tests for the 4 remaining half-word representatives
-/

@[expose] public section

namespace Erdos1045.Secant.Order12

def losing : List ℕ := [0, 2, 4, 10]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem checked_losing : losing.all check = true := by decide +kernel

theorem checked_of_mem {code : ℕ} (hc : code ∈ losing) : check code = true :=
  List.all_eq_true.mp checked_losing code hc

end Erdos1045.Secant.Order12
