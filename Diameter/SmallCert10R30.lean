module

public import Diameter.SmallCert10R30Group2
import Diameter.BuildAfterStationarySamples78Part02

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R30

open Sine

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

def spec : Slice.Spec := (approxR0+approxR20)+approxA0+approxC0

theorem certified : Slice.Covers (f.directBudget book) spec :=
  f.directCover book (partR0.append partR20) partA0 partC0

theorem verified_anchor :
    (certified.form.g 0).abs.hi (1/100000) = true ∧
    (certified.form.g 1).abs.hi (1/100000) = true ∧
    certified.form.winning_lower (correction 9 42 (1/10000)) Z 10000000000 100000000000000000 = true := by
  decide +kernel

theorem gradientLeft : (certified.form.g 0).abs.hi (1/100000) = true := verified_anchor.1

theorem gradientRight : (certified.form.g 1).abs.hi (1/100000) = true := verified_anchor.2.1

theorem negative : certified.form.winning_lower (correction 9 42 (1/10000)) Z 10000000000 100000000000000000 = true := verified_anchor.2.2

end Erdos1045.Small.Cert10R30
