module

public import Diameter.Defs
public import Diameter.IntervalScore
public import Diameter.FiltersTablesG
import Diameter.BuildAfterBoxSamplesE

@[expose] public section

namespace Erdos1045.GridModel

open Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem gap51 : ((2*51 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 51) - (GridTrial.target (2*51) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck51 (by decide +kernel)

theorem gap52 : ((2*52 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 52) - (GridTrial.target (2*52) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck52 (by decide +kernel)

theorem gap53 : ((2*53 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 53) - (GridTrial.target (2*53) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck53 (by decide +kernel)

theorem gap54 : ((2*54 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 54) - (GridTrial.target (2*54) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck54 (by decide +kernel)

theorem gap55 : ((2*55 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 55) - (GridTrial.target (2*55) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck55 (by decide +kernel)

end Erdos1045.GridModel
