module

public import Diameter.Defs
public import Diameter.IntervalScore
public import Diameter.FiltersTablesI
import Diameter.BuildAfterStationaryGrid124MidPart01

@[expose] public section

namespace Erdos1045.GridModel

open Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem gap61 : ((2*61 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 61) - (GridTrial.target (2*61) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck61 (by decide +kernel)

theorem gap62 : ((2*62 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 62) - (GridTrial.target (2*62) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck62 (by decide +kernel)

theorem gap63 : ((2*63 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 63) - (GridTrial.target (2*63) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck63 (by decide +kernel)

end Erdos1045.GridModel
