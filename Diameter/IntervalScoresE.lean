module

public import Diameter.Defs
public import Diameter.IntervalScore
public import Diameter.FiltersTablesE
import Diameter.BuildAfterFiltersDecisionE

@[expose] public section

namespace Erdos1045.GridModel

open Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem gap41 : ((2*41 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 41) - (GridTrial.target (2*41) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck41 (by decide +kernel)

theorem gap42 : ((2*42 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 42) - (GridTrial.target (2*42) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck42 (by decide +kernel)

theorem gap43 : ((2*43 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 43) - (GridTrial.target (2*43) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck43 (by decide +kernel)

theorem gap44 : ((2*44 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 44) - (GridTrial.target (2*44) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck44 (by decide +kernel)

theorem gap45 : ((2*45 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 45) - (GridTrial.target (2*45) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck45 (by decide +kernel)

end Erdos1045.GridModel
