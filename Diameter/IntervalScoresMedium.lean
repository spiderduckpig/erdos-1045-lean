module

public import Diameter.Defs
public import Diameter.IntervalScore
public import Diameter.FiltersProofMedium
import Diameter.BuildAfterSmallCert10R8Group1

@[expose] public section

namespace Erdos1045.GridModel

open Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem gap17 : ((2*17 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 17) - (GridTrial.target (2*17) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck17 (by decide +kernel)

theorem gap18 : ((2*18 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 18) - (GridTrial.target (2*18) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck18 (by decide +kernel)

theorem gap19 : ((2*19 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 19) - (GridTrial.target (2*19) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck19 (by decide +kernel)

theorem gap20 : ((2*20 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 20) - (GridTrial.target (2*20) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck20 (by decide +kernel)

end Erdos1045.GridModel
