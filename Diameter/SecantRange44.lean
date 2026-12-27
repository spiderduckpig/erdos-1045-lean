module

public import Diameter.Defs
public import Diameter.SecantRange42
public import Diameter.SecantFinal44
public import Diameter.StationarySelected44

/-!
# Stationary classification on even orders 34 to 44
-/

@[expose] public section

namespace Erdos1045.Secant

theorem through44 : Through 22 :=
  Through.next_order (k := 21) through42
    ⟨Stationary.Order44.reference, Order44.result⟩

end Erdos1045.Secant
