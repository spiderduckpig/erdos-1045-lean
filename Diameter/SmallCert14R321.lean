module

public import Diameter.SmallCert14R321Cover
public import Diameter.GraphQDirectBudget

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert14R321

open Sine

open Stationary.Order14

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

theorem verified_anchor :
    (certified.form.g 0).abs.hi (1/100000) = true ∧
    (certified.form.g 1).abs.hi (1/100000) = true ∧
    certified.form.winning_lower (correction 13 88 (1/10000)) Z 10000000000 100000000000000000 = true := by
  decide +kernel

theorem gradientLeft : (certified.form.g 0).abs.hi (1/100000) = true := verified_anchor.1

theorem gradientRight : (certified.form.g 1).abs.hi (1/100000) = true := verified_anchor.2.1

theorem negative : certified.form.winning_lower (correction 13 88 (1/10000)) Z 10000000000 100000000000000000 = true := verified_anchor.2.2

end Erdos1045.Small.Cert14R321
