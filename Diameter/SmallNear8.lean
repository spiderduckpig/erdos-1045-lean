module

public import Diameter.SmallNear
public import Diameter.StationarySine8

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Order8

def nearNum (i : ℕ) : ℕ := match i with
  | 1 => 398887799273122111
  | 2 => 797775598546244222
  | 3 => 1169270271283364290
  | 4 => 1534592452503381165
  | 5 => 1969684126068018730
  | 6 => 2404775799632656296
  | 7 => 2770097980852673171
  | _ => 0

def nearQ (i : ℕ) : ℚ := (nearNum i : ℚ) / 10^18

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 9000 in
theorem tight_angles : layout.checkFine center nearQ = true := by decide +kernel

theorem refined (i : ℕ) (hi : i < 8) : |seed.t i - (nearQ i : ℝ)| ≤ 1/10^16 :=
  layout.fine_near stationary valid root_mem tight_angles i hi

end Erdos1045.Stationary.Order8
