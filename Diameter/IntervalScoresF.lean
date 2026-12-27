module

public import Diameter.Defs
public import Diameter.IntervalScore
public import Diameter.FiltersTablesF
import Diameter.BuildAfterIntervalPotentialProofI

@[expose] public section

namespace Erdos1045.GridModel

open Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem gap46 : ((2*46 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 46) - (GridTrial.target (2*46) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck46 (by decide +kernel)

theorem gap47 : ((2*47 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 47) - (GridTrial.target (2*47) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck47 (by decide +kernel)

theorem gap48 : ((2*48 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 48) - (GridTrial.target (2*48) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck48 (by decide +kernel)

theorem gap49 : ((2*49 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 49) - (GridTrial.target (2*49) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck49 (by decide +kernel)

theorem gap50 : ((2*50 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 50) - (GridTrial.target (2*50) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck50 (by decide +kernel)

end Erdos1045.GridModel
