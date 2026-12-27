module

public import Diameter.Defs
public import Diameter.RegularMediumGrid
public import Diameter.FiltersTablesB
public import Diameter.FourierReplay58
public import Diameter.IntervalProofC
public import Diameter.ProjectionPSDRowsB

/-!
# Bounds for the stationary comparisons at orders 48 through 60

These orders require the next groups of spectral prices, intermediate
angles and positive semidefinite matrix tests.
-/

@[expose] public section

namespace Erdos1045.Word

open Cone.Plain Spectral.Prices

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem local_further {m : ℕ} [NeZero m] (hl : 24 ≤ m) (hu : m ≤ 30)
    (hb : ∀ s : Fin (2 * m) → Bool, Anti s → Box.score s ≤ Box.score (canonical m)) :
    Localizes m ∧ GridRegion m := by
  apply local_of_replay (by omega) (by omega) hb
  · interval_cases m
    · exact score_cap_grid (m := 24) (by decide) Filters.gridCheck24 (by decide +kernel)
    · exact score_cap_grid (m := 25) (by decide) Filters.gridCheck25 (by decide +kernel)
    · exact score_cap_grid (m := 26) (by decide) Filters.gridCheck26 (by decide +kernel)
    · exact score_cap_grid (m := 27) (by decide) Filters.gridCheck27 (by decide +kernel)
    · exact score_cap_grid (m := 28) (by decide) Filters.gridCheck28 (by decide +kernel)
    · exact score_cap_grid (m := 29) (by decide) Filters.gridCheck29 (by decide +kernel)
    · exact score_cap_grid (m := 30) (by decide) Filters.gridCheck30 (by decide +kernel)
  · interval_cases m
    · exact replay48
    · exact replay50
    · exact replay52
    · exact replay54
    · exact replay56
    · exact replay58
    · exact replay60
  · interval_cases m
    · exact PSD.check48
    · exact PSD.check50
    · exact PSD.check52
    · exact PSD.check54
    · exact PSD.check56
    · exact PSD.check58
    · exact PSD.check60
  · interval_cases m
    · exact GridAngle.Ticks.middle48
    · exact GridAngle.Ticks.middle50
    · exact GridAngle.Ticks.middle52
    · exact GridAngle.Ticks.middle54
    · exact GridAngle.Ticks.middle56
    · exact GridAngle.Ticks.middle58
    · exact GridAngle.Ticks.middle60

end Erdos1045.Word
