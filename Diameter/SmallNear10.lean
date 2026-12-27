module

public import Diameter.SmallNear
public import Diameter.StationarySine10
import Diameter.BuildAfterStationaryGrid30

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Order10

def nearNum (i : ℕ) : ℕ := match i with
  | 1 => 296730079060563834
  | 2 => 631749726001694380
  | 3 => 925079855549305450
  | 4 => 1218409985096916519
  | 5 => 1553429632038047065
  | 6 => 1850159711098610899
  | 7 => 2173183393848257505
  | 8 => 2495876182344202069
  | 9 => 2818568970840146632
  | _ => 0

def nearQ (i : ℕ) : ℚ := (nearNum i : ℚ) / 10^18

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 9000 in
theorem tight_angles : layout.checkFine center nearQ = true := by decide +kernel

theorem refined (i : ℕ) (hi : i < 10) : |seed.t i - (nearQ i : ℝ)| ≤ 1/10^16 :=
  layout.fine_near stationary valid root_mem tight_angles i hi

end Erdos1045.Stationary.Order10
