module

public import Diameter.Defs
public import Diameter.SecantRange40
public import Diameter.SecantFinal42
public import Diameter.StationarySelected42

/-!
# Stationary classification on even orders 34 to 42
-/

@[expose] public section

namespace Erdos1045.Secant

theorem through42 : Through 21 :=
  Through.next_order (k := 20) through40
    ⟨Stationary.Order42.reference, Order42.result⟩

end Erdos1045.Secant
