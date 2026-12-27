module

public import Diameter.Defs
public import Diameter.SecantDispatchBase
public import Diameter.SecantFinal34
public import Diameter.StationarySelected34

/-!
# Stationary classification on even orders 34 to 34
-/

@[expose] public section

namespace Erdos1045.Secant

theorem through34 : Through 17 :=
  Through.next_order (k := 16) Through.start
    ⟨Stationary.Order34.reference, Order34.result⟩

end Erdos1045.Secant
