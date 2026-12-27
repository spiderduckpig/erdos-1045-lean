module

public import Diameter.Defs
public import Diameter.IntervalScore
public import Diameter.FiltersTablesH
import Diameter.BuildAfterStationaryGrid120MidPart01

@[expose] public section

namespace Erdos1045.GridModel

open Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem gap56 : ((2*56 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 56) - (GridTrial.target (2*56) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck56 (by decide +kernel)

theorem gap57 : ((2*57 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 57) - (GridTrial.target (2*57) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck57 (by decide +kernel)

theorem gap58 : ((2*58 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 58) - (GridTrial.target (2*58) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck58 (by decide +kernel)

theorem gap59 : ((2*59 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 59) - (GridTrial.target (2*59) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck59 (by decide +kernel)

theorem gap60 : ((2*60 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 60) - (GridTrial.target (2*60) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck60 (by decide +kernel)

end Erdos1045.GridModel
