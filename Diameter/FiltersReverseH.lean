module

public import Diameter.FiltersFast
public import Diameter.FiltersTablesH
import Diameter.BuildAfterStationaryGrid94Part01

@[expose] public section

namespace Erdos1045.Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem reverse56 : reverseCheck 56 reps56 prices56 2120603 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered56 (hi : Improves 56) (x : ℕ) (hx : x < 2 ^ 56)
    (hL : loss 56 x < (cutoff 112 : ℝ)) : Covered 56 reps56 x :=
  reverseCheck_sound accurate56 limit56 reverse56 hi x hx hL

theorem reverse57 : reverseCheck 57 reps57 prices57 2190871 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered57 (hi : Improves 57) (x : ℕ) (hx : x < 2 ^ 57)
    (hL : loss 57 x < (cutoff 114 : ℝ)) : Covered 57 reps57 x :=
  reverseCheck_sound accurate57 limit57 reverse57 hi x hx hL

theorem reverse58 : reverseCheck 58 reps58 prices58 2264530 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered58 (hi : Improves 58) (x : ℕ) (hx : x < 2 ^ 58)
    (hL : loss 58 x < (cutoff 116 : ℝ)) : Covered 58 reps58 x :=
  reverseCheck_sound accurate58 limit58 reverse58 hi x hx hL

theorem reverse59 : reverseCheck 59 reps59 prices59 2352018 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered59 (hi : Improves 59) (x : ℕ) (hx : x < 2 ^ 59)
    (hL : loss 59 x < (cutoff 118 : ℝ)) : Covered 59 reps59 x :=
  reverseCheck_sound accurate59 limit59 reverse59 hi x hx hL

theorem reverse60 : reverseCheck 60 reps60 prices60 2430412 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered60 (hi : Improves 60) (x : ℕ) (hx : x < 2 ^ 60)
    (hL : loss 60 x < (cutoff 120 : ℝ)) : Covered 60 reps60 x :=
  reverseCheck_sound accurate60 limit60 reverse60 hi x hx hL

end Erdos1045.Filters
