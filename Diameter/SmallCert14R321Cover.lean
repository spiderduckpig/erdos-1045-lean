module

public import Diameter.SmallCert14R321Group7

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert14R321

open Sine

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

def spec : Slice.Spec := ((((approxR0+approxR20)+approxR40)+approxR60)+approxR80)+(approxA0+approxA20)+approxC0

theorem certified : Slice.Covers (f.qDirectBudget book) spec :=
  f.qCover book ((((sliceR0.append sliceR20).append sliceR40).append sliceR60).append sliceR80) (sliceA0.append sliceA20) sliceC0

end Erdos1045.Small.Cert14R321
