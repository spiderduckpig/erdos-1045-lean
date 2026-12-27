module

public import Diameter.WordCheckAngles
public import Diameter.IntervalPrice16
public import Diameter.FiltersBest16
import Diameter.BuildAfterPruneSixGeometry

/-!
# The order-sixteen instance of the finite induction
-/

@[expose] public section

namespace Erdos1045.Cone.Plain

theorem totals16 : Totals 16 (Box.score (Word.canonical 8)) :=
  fun _ hj b => prices16 hj b

theorem localizes16_of_checks
    (hs : ∀ x : Fin (2 * 8) → ℂ, Dual.Step 8 x)
    (hg : GridChecks 16) (hr : Rectangles 16) (hm : Matrices 16) :
    Word.Localizes 8 :=
  localizes_of_numeric (by decide) (by decide) hs (fun _ => Filters.best16) hg hr hm totals16

end Erdos1045.Cone.Plain
