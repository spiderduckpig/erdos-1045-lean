module

public import Diameter.Defs
public import Diameter.SecantRange38
public import Diameter.SecantFinal40
public import Diameter.StationarySelected40

/-!
# Stationary classification on even orders 34 to 40
-/

@[expose] public section

namespace Erdos1045.Secant

theorem through40 : Through 20 :=
  Through.next_order (k := 19) through38
    ⟨Stationary.Order40.reference, Order40.result⟩

end Erdos1045.Secant
