module

public import Diameter.Defs
public import Diameter.IntervalScore
public import Diameter.FiltersTablesB
import Diameter.BuildAfterSecantClose34

@[expose] public section

namespace Erdos1045.GridModel

open Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem gap26 : ((2*26 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 26) - (GridTrial.target (2*26) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck26 (by decide +kernel)

theorem gap27 : ((2*27 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 27) - (GridTrial.target (2*27) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck27 (by decide +kernel)

theorem gap28 : ((2*28 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 28) - (GridTrial.target (2*28) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck28 (by decide +kernel)

theorem gap29 : ((2*29 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 29) - (GridTrial.target (2*29) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck29 (by decide +kernel)

theorem gap30 : ((2*30 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 30) - (GridTrial.target (2*30) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck30 (by decide +kernel)

end Erdos1045.GridModel
