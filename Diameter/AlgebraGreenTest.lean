module

public import Diameter.AlgebraGreen
public import Diameter.EvenWindow

/-!
# Kernel test from the Green error bounds
-/

@[expose] public section

namespace Erdos1045.Box.Green

theorem kernel_test {m : ℕ} (hm : 64 ≤ m) (he : Bounds m) : Box.KernelTest m :=
  EvenTrial.kernel_test (by omega) (near_bound hm he) (first_bound hm he) (last_bound hm he)

end Erdos1045.Box.Green
