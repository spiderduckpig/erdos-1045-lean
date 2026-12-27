module

public import Diameter.FiltersFast
public import Diameter.FiltersTablesF
import Diameter.BuildAfterStationaryGrid102MidPart01

@[expose] public section

namespace Erdos1045.Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem reverse46 : reverseCheck 46 reps46 prices46 1422217 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered46 (hi : Improves 46) (x : ℕ) (hx : x < 2 ^ 46)
    (hL : loss 46 x < (cutoff 92 : ℝ)) : Covered 46 reps46 x :=
  reverseCheck_sound accurate46 limit46 reverse46 hi x hx hL

theorem reverse47 : reverseCheck 47 reps47 prices47 1490574 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered47 (hi : Improves 47) (x : ℕ) (hx : x < 2 ^ 47)
    (hL : loss 47 x < (cutoff 94 : ℝ)) : Covered 47 reps47 x :=
  reverseCheck_sound accurate47 limit47 reverse47 hi x hx hL

theorem reverse48 : reverseCheck 48 reps48 prices48 1552522 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered48 (hi : Improves 48) (x : ℕ) (hx : x < 2 ^ 48)
    (hL : loss 48 x < (cutoff 96 : ℝ)) : Covered 48 reps48 x :=
  reverseCheck_sound accurate48 limit48 reverse48 hi x hx hL

theorem reverse49 : reverseCheck 49 reps49 prices49 1628374 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered49 (hi : Improves 49) (x : ℕ) (hx : x < 2 ^ 49)
    (hL : loss 49 x < (cutoff 98 : ℝ)) : Covered 49 reps49 x :=
  reverseCheck_sound accurate49 limit49 reverse49 hi x hx hL

theorem reverse50 : reverseCheck 50 reps50 prices50 1695457 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered50 (hi : Improves 50) (x : ℕ) (hx : x < 2 ^ 50)
    (hL : loss 50 x < (cutoff 100 : ℝ)) : Covered 50 reps50 x :=
  reverseCheck_sound accurate50 limit50 reverse50 hi x hx hL

end Erdos1045.Filters
