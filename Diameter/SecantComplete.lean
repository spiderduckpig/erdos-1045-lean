module

public import Diameter.Defs
public import Diameter.SecantRange46
public import Diameter.SecantReduction
public import Diameter.SecantSelectedRows
public import Diameter.SecantDirectRows
import Diameter.BuildGroup0444

/-!
# Classification of the intervening even orders
-/

@[expose] public section

namespace Erdos1045.Secant.Replay

theorem accepted : AllAccepted :=
  accepted_of_rows selected_rows direct_comparisons

theorem classified_above_46 : Beyond 23 :=
  remainder_of_acceptance accepted

theorem classified_finite : Through 63 :=
  through46.join classified_above_46

end Erdos1045.Secant.Replay
