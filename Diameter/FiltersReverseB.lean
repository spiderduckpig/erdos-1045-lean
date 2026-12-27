module

public import Diameter.FiltersFast
public import Diameter.FiltersTablesB

@[expose] public section

namespace Erdos1045.Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem reverse26 : reverseCheck 26 reps26 prices26 472743 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered26 (hi : Improves 26) (x : ℕ) (hx : x < 2 ^ 26)
    (hL : loss 26 x < (cutoff 52 : ℝ)) : Covered 26 reps26 x :=
  reverseCheck_sound accurate26 limit26 reverse26 hi x hx hL

theorem reverse27 : reverseCheck 27 reps27 prices27 508477 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered27 (hi : Improves 27) (x : ℕ) (hx : x < 2 ^ 27)
    (hL : loss 27 x < (cutoff 54 : ℝ)) : Covered 27 reps27 x :=
  reverseCheck_sound accurate27 limit27 reverse27 hi x hx hL

theorem reverse28 : reverseCheck 28 reps28 prices28 547588 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered28 (hi : Improves 28) (x : ℕ) (hx : x < 2 ^ 28)
    (hL : loss 28 x < (cutoff 56 : ℝ)) : Covered 28 reps28 x :=
  reverseCheck_sound accurate28 limit28 reverse28 hi x hx hL

theorem reverse29 : reverseCheck 29 reps29 prices29 588420 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered29 (hi : Improves 29) (x : ℕ) (hx : x < 2 ^ 29)
    (hL : loss 29 x < (cutoff 58 : ℝ)) : Covered 29 reps29 x :=
  reverseCheck_sound accurate29 limit29 reverse29 hi x hx hL

theorem reverse30 : reverseCheck 30 reps30 prices30 620233 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered30 (hi : Improves 30) (x : ℕ) (hx : x < 2 ^ 30)
    (hL : loss 30 x < (cutoff 60 : ℝ)) : Covered 30 reps30 x :=
  reverseCheck_sound accurate30 limit30 reverse30 hi x hx hL

end Erdos1045.Filters
