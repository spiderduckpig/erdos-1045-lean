module

public import Diameter.SmallCert12R99Data
public import Diameter.SaturationPackDirect

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert12R99

open Sine

open Stationary.Order12

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

theorem verified_anchor :
    (((f.directBudget book).asForm).g 0).abs.hi (1/100000) = true ∧
    (((f.directBudget book).asForm).g 1).abs.hi (1/100000) = true ∧
    ((f.directBudget book).asForm).winning_lower (correction 11 63 (1/10000)) Z 10000000000 100000000000000000 = true := by
  decide +kernel

theorem gradientLeft : (((f.directBudget book).asForm).g 0).abs.hi (1/100000) = true := verified_anchor.1

theorem gradientRight : (((f.directBudget book).asForm).g 1).abs.hi (1/100000) = true := verified_anchor.2.1

theorem negative : ((f.directBudget book).asForm).winning_lower (correction 11 63 (1/10000)) Z 10000000000 100000000000000000 = true := verified_anchor.2.2

end Erdos1045.Small.Cert12R99
