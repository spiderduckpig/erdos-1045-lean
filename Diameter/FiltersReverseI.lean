module

public import Diameter.FiltersFast
public import Diameter.FiltersTablesI
import Diameter.BuildAfterStationaryGrid100MidPart01

@[expose] public section

namespace Erdos1045.Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem reverse61 : reverseCheck 61 reps61 prices61 2522862 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered61 (hi : Improves 61) (x : ℕ) (hx : x < 2 ^ 61)
    (hL : loss 61 x < (cutoff 122 : ℝ)) : Covered 61 reps61 x :=
  reverseCheck_sound accurate61 limit61 reverse61 hi x hx hL

theorem reverse62 : reverseCheck 62 reps62 prices62 2606325 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered62 (hi : Improves 62) (x : ℕ) (hx : x < 2 ^ 62)
    (hL : loss 62 x < (cutoff 124 : ℝ)) : Covered 62 reps62 x :=
  reverseCheck_sound accurate62 limit62 reverse62 hi x hx hL

theorem reverse63 : reverseCheck 63 reps63 prices63 2691214 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered63 (hi : Improves 63) (x : ℕ) (hx : x < 2 ^ 63)
    (hL : loss 63 x < (cutoff 126 : ℝ)) : Covered 63 reps63 x :=
  reverseCheck_sound accurate63 limit63 reverse63 hi x hx hL

end Erdos1045.Filters
