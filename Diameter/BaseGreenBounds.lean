module

public import Diameter.BaseGreen
public import Diameter.BoxGreenFormula

@[expose] public section

namespace Erdos1045.Box.Green

/-- The asymmetric error bounds hold for every half-order at least 64. -/
theorem green_bounds {m : ℕ} (hm : 64 ≤ m) : Bounds m :=
  bounds_of_formula hm (green_formula (by omega))

end Erdos1045.Box.Green
