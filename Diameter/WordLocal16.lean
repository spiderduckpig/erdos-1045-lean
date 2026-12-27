module

public import Diameter.WordRegion16
public import Diameter.IntervalMiddle16
import Diameter.BuildAfterStationarySelected38

/-!
# Geometric reduction at order sixteen
-/

@[expose] public section

namespace Erdos1045.Word

open Secant GridAngle

theorem region16 (h : Localizes 8) :
    Region 8 Order16.capAngle Order16.capLength Order16.tau Order16.delta :=
  region16_of_middle h (fun _ hz ho hg hb _ hk hk' => At16.middle ho hg hz hb.1 hb.2 hk hk')

theorem description16_of_certificates (h : Localizes 8)
    (hn : SecantMatrix.NegDef Order16.rootMatrix)
    (he : ∀ r ∈ Filters.reps8.tail,
      Loser (Filters.word 8 r) Order16.capAngle Order16.capLength Order16.tau Order16.delta) :
    Description (m := 8) (Stationary.points Stationary.Order16.root) :=
  description_secant_small (by decide) (by decide) (noLong16 h) (region16 h)
    (Order16.winner_of_negative hn) he

end Erdos1045.Word
