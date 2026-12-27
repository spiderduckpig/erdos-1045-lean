module

public import Diameter.FiltersFast
public import Diameter.FiltersTablesA

@[expose] public section

namespace Erdos1045.Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem reverse21 : reverseCheck 21 reps21 prices21 305998 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered21 (hi : Improves 21) (x : ℕ) (hx : x < 2 ^ 21)
    (hL : loss 21 x < (cutoff 42 : ℝ)) : Covered 21 reps21 x :=
  reverseCheck_sound accurate21 limit21 reverse21 hi x hx hL

theorem reverse22 : reverseCheck 22 reps22 prices22 330430 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered22 (hi : Improves 22) (x : ℕ) (hx : x < 2 ^ 22)
    (hL : loss 22 x < (cutoff 44 : ℝ)) : Covered 22 reps22 x :=
  reverseCheck_sound accurate22 limit22 reverse22 hi x hx hL

theorem reverse23 : reverseCheck 23 reps23 prices23 357972 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered23 (hi : Improves 23) (x : ℕ) (hx : x < 2 ^ 23)
    (hL : loss 23 x < (cutoff 46 : ℝ)) : Covered 23 reps23 x :=
  reverseCheck_sound accurate23 limit23 reverse23 hi x hx hL

theorem reverse24 : reverseCheck 24 reps24 prices24 395812 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered24 (hi : Improves 24) (x : ℕ) (hx : x < 2 ^ 24)
    (hL : loss 24 x < (cutoff 48 : ℝ)) : Covered 24 reps24 x :=
  reverseCheck_sound accurate24 limit24 reverse24 hi x hx hL

theorem reverse25 : reverseCheck 25 reps25 prices25 438390 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered25 (hi : Improves 25) (x : ℕ) (hx : x < 2 ^ 25)
    (hL : loss 25 x < (cutoff 50 : ℝ)) : Covered 25 reps25 x :=
  reverseCheck_sound accurate25 limit25 reverse25 hi x hx hL

end Erdos1045.Filters
