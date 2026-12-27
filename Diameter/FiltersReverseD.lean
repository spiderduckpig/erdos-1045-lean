module

public import Diameter.FiltersFast
public import Diameter.FiltersTablesD
import Diameter.BuildAfterStationarySamples96Part01

@[expose] public section

namespace Erdos1045.Filters

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem reverse36 : reverseCheck 36 reps36 prices36 874204 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered36 (hi : Improves 36) (x : ℕ) (hx : x < 2 ^ 36)
    (hL : loss 36 x < (cutoff 72 : ℝ)) : Covered 36 reps36 x :=
  reverseCheck_sound accurate36 limit36 reverse36 hi x hx hL

theorem reverse37 : reverseCheck 37 reps37 prices37 933502 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered37 (hi : Improves 37) (x : ℕ) (hx : x < 2 ^ 37)
    (hL : loss 37 x < (cutoff 74 : ℝ)) : Covered 37 reps37 x :=
  reverseCheck_sound accurate37 limit37 reverse37 hi x hx hL

theorem reverse38 : reverseCheck 38 reps38 prices38 984227 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered38 (hi : Improves 38) (x : ℕ) (hx : x < 2 ^ 38)
    (hL : loss 38 x < (cutoff 76 : ℝ)) : Covered 38 reps38 x :=
  reverseCheck_sound accurate38 limit38 reverse38 hi x hx hL

theorem reverse39 : reverseCheck 39 reps39 prices39 1036336 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered39 (hi : Improves 39) (x : ℕ) (hx : x < 2 ^ 39)
    (hL : loss 39 x < (cutoff 78 : ℝ)) : Covered 39 reps39 x :=
  reverseCheck_sound accurate39 limit39 reverse39 hi x hx hL

theorem reverse40 : reverseCheck 40 reps40 prices40 1091828 = true := by
  rw [← Packed.fastCheck_eq]
  decide +kernel

theorem filtered40 (hi : Improves 40) (x : ℕ) (hx : x < 2 ^ 40)
    (hL : loss 40 x < (cutoff 80 : ℝ)) : Covered 40 reps40 x :=
  reverseCheck_sound accurate40 limit40 reverse40 hi x hx hL

end Erdos1045.Filters
