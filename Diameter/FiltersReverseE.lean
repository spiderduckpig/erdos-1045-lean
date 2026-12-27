module

public import Diameter.FiltersFast
public import Diameter.FiltersTablesE
import Diameter.BuildGroup0057

@[expose] public section

namespace Erdos1045.Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem reverse41 : reverseCheck 41 reps41 prices41 1148899 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered41 (hi : Improves 41) (x : ℕ) (hx : x < 2 ^ 41)
    (hL : loss 41 x < (cutoff 82 : ℝ)) : Covered 41 reps41 x :=
  reverseCheck_sound accurate41 limit41 reverse41 hi x hx hL

theorem reverse42 : reverseCheck 42 reps42 prices42 1196920 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered42 (hi : Improves 42) (x : ℕ) (hx : x < 2 ^ 42)
    (hL : loss 42 x < (cutoff 84 : ℝ)) : Covered 42 reps42 x :=
  reverseCheck_sound accurate42 limit42 reverse42 hi x hx hL

theorem reverse43 : reverseCheck 43 reps43 prices43 1258548 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered43 (hi : Improves 43) (x : ℕ) (hx : x < 2 ^ 43)
    (hL : loss 43 x < (cutoff 86 : ℝ)) : Covered 43 reps43 x :=
  reverseCheck_sound accurate43 limit43 reverse43 hi x hx hL

theorem reverse44 : reverseCheck 44 reps44 prices44 1311258 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered44 (hi : Improves 44) (x : ℕ) (hx : x < 2 ^ 44)
    (hL : loss 44 x < (cutoff 88 : ℝ)) : Covered 44 reps44 x :=
  reverseCheck_sound accurate44 limit44 reverse44 hi x hx hL

theorem reverse45 : reverseCheck 45 reps45 prices45 1365199 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered45 (hi : Improves 45) (x : ℕ) (hx : x < 2 ^ 45)
    (hL : loss 45 x < (cutoff 90 : ℝ)) : Covered 45 reps45 x :=
  reverseCheck_sound accurate45 limit45 reverse45 hi x hx hL

end Erdos1045.Filters
