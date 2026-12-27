module

public import Diameter.Defs
public import Diameter.SecantRange34
public import Diameter.SecantFinal36
public import Diameter.StationarySelected36

/-!
# Stationary classification on even orders 34 to 36
-/

@[expose] public section

namespace Erdos1045.Secant

theorem through36 : Through 18 :=
  Through.next_order (k := 17) through34
    ⟨Stationary.Order36.reference, Order36.result⟩

end Erdos1045.Secant
