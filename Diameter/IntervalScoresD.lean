module

public import Diameter.Defs
public import Diameter.IntervalScore
public import Diameter.FiltersTablesD
import Diameter.BuildAfterFiltersDecisionD

@[expose] public section

namespace Erdos1045.GridModel

open Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem gap36 : ((2*36 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 36) - (GridTrial.target (2*36) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck36 (by decide +kernel)

theorem gap37 : ((2*37 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 37) - (GridTrial.target (2*37) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck37 (by decide +kernel)

theorem gap38 : ((2*38 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 38) - (GridTrial.target (2*38) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck38 (by decide +kernel)

theorem gap39 : ((2*39 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 39) - (GridTrial.target (2*39) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck39 (by decide +kernel)

theorem gap40 : ((2*40 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 40) - (GridTrial.target (2*40) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck40 (by decide +kernel)

end Erdos1045.GridModel
