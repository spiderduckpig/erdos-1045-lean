module

public import Diameter.Defs
public import Diameter.IntervalScore
public import Diameter.FiltersTablesC
import Diameter.BuildAfterBoxSamplesC

@[expose] public section

namespace Erdos1045.GridModel

open Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem gap31 : ((2*31 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 31) - (GridTrial.target (2*31) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck31 (by decide +kernel)

theorem gap32 : ((2*32 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 32) - (GridTrial.target (2*32) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck32 (by decide +kernel)

theorem gap33 : ((2*33 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 33) - (GridTrial.target (2*33) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck33 (by decide +kernel)

theorem gap34 : ((2*34 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 34) - (GridTrial.target (2*34) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck34 (by decide +kernel)

theorem gap35 : ((2*35 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 35) - (GridTrial.target (2*35) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck35 (by decide +kernel)

end Erdos1045.GridModel
