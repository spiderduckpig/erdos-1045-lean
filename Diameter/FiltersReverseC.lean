module

public import Diameter.FiltersFast
public import Diameter.FiltersTablesC
import Diameter.BuildAfterStationarySamples100MidPart01

@[expose] public section

namespace Erdos1045.Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem reverse31 : reverseCheck 31 reps31 prices31 665490 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered31 (hi : Improves 31) (x : ℕ) (hx : x < 2 ^ 31)
    (hL : loss 31 x < (cutoff 62 : ℝ)) : Covered 31 reps31 x :=
  reverseCheck_sound accurate31 limit31 reverse31 hi x hx hL

theorem reverse32 : reverseCheck 32 reps32 prices32 70099811 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered32 (hi : Improves 32) (x : ℕ) (hx : x < 2 ^ 32)
    (hL : loss 32 x < (cutoff 64 : ℝ)) : Covered 32 reps32 x :=
  reverseCheck_sound accurate32 limit32 reverse32 hi x hx hL

theorem reverse33 : reverseCheck 33 reps33 prices33 739651 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered33 (hi : Improves 33) (x : ℕ) (hx : x < 2 ^ 33)
    (hL : loss 33 x < (cutoff 66 : ℝ)) : Covered 33 reps33 x :=
  reverseCheck_sound accurate33 limit33 reverse33 hi x hx hL

theorem reverse34 : reverseCheck 34 reps34 prices34 780327 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered34 (hi : Improves 34) (x : ℕ) (hx : x < 2 ^ 34)
    (hL : loss 34 x < (cutoff 68 : ℝ)) : Covered 34 reps34 x :=
  reverseCheck_sound accurate34 limit34 reverse34 hi x hx hL

theorem reverse35 : reverseCheck 35 reps35 prices35 828721 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered35 (hi : Improves 35) (x : ℕ) (hx : x < 2 ^ 35)
    (hL : loss 35 x < (cutoff 70 : ℝ)) : Covered 35 reps35 x :=
  reverseCheck_sound accurate35 limit35 reverse35 hi x hx hL

end Erdos1045.Filters
