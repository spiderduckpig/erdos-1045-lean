module

public import Diameter.SmallNear
public import Diameter.StationarySine12

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Order12

def nearNum (i : ℕ) : ℕ := match i with
  | 1 => 261840524835101122
  | 2 => 523681049670202243
  | 3 => 785439300433399995
  | 4 => 1047197551196597746
  | 5 => 1309038076031698868
  | 6 => 1570878600866799990
  | 7 => 1832636851629997741
  | 8 => 2094395102393195492
  | 9 => 2356235627228296614
  | 10 => 2618076152063397736
  | 11 => 2879834402826595487
  | _ => 0

def nearQ (i : ℕ) : ℚ := (nearNum i : ℚ) / 10^18

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 9000 in
theorem tight_angles : layout.checkFine center nearQ = true := by decide +kernel

theorem refined (i : ℕ) (hi : i < 12) : |seed.t i - (nearQ i : ℝ)| ≤ 1/10^16 :=
  layout.fine_near stationary valid root_mem tight_angles i hi

end Erdos1045.Stationary.Order12
