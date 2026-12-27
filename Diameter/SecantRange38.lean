module

public import Diameter.Defs
public import Diameter.SecantRange36
public import Diameter.SecantFinal38
public import Diameter.StationarySelected38

/-!
# Stationary classification on even orders 34 to 38
-/

@[expose] public section

namespace Erdos1045.Secant

theorem through38 : Through 19 :=
  Through.next_order (k := 18) through36
    ⟨Stationary.Order38.reference, Order38.result⟩

end Erdos1045.Secant
