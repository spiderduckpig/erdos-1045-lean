module

public import Diameter.FiltersFast
public import Diameter.FiltersTablesG
import Diameter.BuildAfterStationaryGrid98Part01

@[expose] public section

namespace Erdos1045.Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem reverse51 : reverseCheck 51 reps51 prices51 1763992 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered51 (hi : Improves 51) (x : ℕ) (hx : x < 2 ^ 51)
    (hL : loss 51 x < (cutoff 102 : ℝ)) : Covered 51 reps51 x :=
  reverseCheck_sound accurate51 limit51 reverse51 hi x hx hL

theorem reverse52 : reverseCheck 52 reps52 prices52 1835815 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered52 (hi : Improves 52) (x : ℕ) (hx : x < 2 ^ 52)
    (hL : loss 52 x < (cutoff 104 : ℝ)) : Covered 52 reps52 x :=
  reverseCheck_sound accurate52 limit52 reverse52 hi x hx hL

theorem reverse53 : reverseCheck 53 reps53 prices53 1909312 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered53 (hi : Improves 53) (x : ℕ) (hx : x < 2 ^ 53)
    (hL : loss 53 x < (cutoff 106 : ℝ)) : Covered 53 reps53 x :=
  reverseCheck_sound accurate53 limit53 reverse53 hi x hx hL

theorem reverse54 : reverseCheck 54 reps54 prices54 1973623 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered54 (hi : Improves 54) (x : ℕ) (hx : x < 2 ^ 54)
    (hL : loss 54 x < (cutoff 108 : ℝ)) : Covered 54 reps54 x :=
  reverseCheck_sound accurate54 limit54 reverse54 hi x hx hL

theorem reverse55 : reverseCheck 55 reps55 prices55 2051659 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered55 (hi : Improves 55) (x : ℕ) (hx : x < 2 ^ 55)
    (hL : loss 55 x < (cutoff 110 : ℝ)) : Covered 55 reps55 x :=
  reverseCheck_sound accurate55 limit55 reverse55 hi x hx hL

end Erdos1045.Filters
