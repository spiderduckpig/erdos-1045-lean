module

public import Diameter.Defs
public import Diameter.SecantCheck16

/-!
# Price tests for the eleven remaining half-word representatives
-/

@[expose] public section

namespace Erdos1045.Secant.Order16

def losing : List ℕ := [12, 44, 20, 36, 42, 8, 18, 10, 4, 2, 0]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem checked_losing : losing.all check = true := by decide +kernel

theorem checked_of_mem {code : ℕ} (hc : code ∈ losing) : check code = true :=
  List.all_eq_true.mp checked_losing code hc

end Erdos1045.Secant.Order16
