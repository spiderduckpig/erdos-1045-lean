module

public import Diameter.Defs
public import Diameter.AlgebraGreenTest
public import Diameter.BaseGreenBounds

/-!
# Kernel and price inequalities at all even orders from 128
-/

@[expose] public section

namespace Erdos1045.EvenTrial

variable {m : ℕ}

/-- The finite Green formula supplies all the endpoint bounds in the kernel test. -/
theorem kernel_test_large (hm : 64 ≤ m) : Box.KernelTest m :=
  Box.Green.kernel_test hm (Box.Green.green_bounds hm)

/-- At the repeated run length the price exceeds twelve. -/
theorem price_large (hm : 64 ≤ m) : 12 < Box.price m (Word.width m) :=
  Box.Green.price_bound hm (Box.Green.green_bounds hm)

end Erdos1045.EvenTrial
