module

public import Diameter.Defs
public import Diameter.SecantRange44
public import Diameter.SecantFinal46
public import Diameter.StationarySelected46

/-!
# Stationary classification on even orders 34 to 46
-/

@[expose] public section

namespace Erdos1045.Secant

theorem through46 : Through 23 :=
  Through.next_order (k := 22) through44
    ⟨Stationary.Order46.reference, Order46.result⟩

end Erdos1045.Secant
