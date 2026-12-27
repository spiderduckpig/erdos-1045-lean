module

public import Diameter.Defs
public import Diameter.IntervalScore
public import Diameter.FiltersTablesA
import Diameter.BuildAfterWordJointRefined

@[expose] public section

namespace Erdos1045.GridModel

open Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem gap21 : ((2*21 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 21) - (GridTrial.target (2*21) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck21 (by decide +kernel)

theorem gap22 : ((2*22 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 22) - (GridTrial.target (2*22) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck22 (by decide +kernel)

theorem gap23 : ((2*23 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 23) - (GridTrial.target (2*23) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck23 (by decide +kernel)

theorem gap24 : ((2*24 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 24) - (GridTrial.target (2*24) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck24 (by decide +kernel)

theorem gap25 : ((2*25 : ℕ) : ℝ)^2 *
    (Box.score (Word.canonical 25) - (GridTrial.target (2*25) : ℝ)) < 0.299369 :=
  gap_of_check (by decide) gridCheck25 (by decide +kernel)

end Erdos1045.GridModel
