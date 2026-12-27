module

public import Diameter.SmallNear
public import Diameter.StationarySine14

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Order14

def nearNum (i : ℕ) : ℕ := match i with
  | 1 => 225719546375808833
  | 2 => 449973812151338497
  | 3 => 674228077926868162
  | 4 => 899947624302676995
  | 5 => 1119274475672471161
  | 6 => 1339330787448569672
  | 7 => 1571395843278778337
  | 8 => 1788704024810206482
  | 9 => 2020770138946235117
  | 10 => 2252836253082263751
  | 11 => 2470144434613691897
  | 12 => 2702209490443900562
  | 13 => 2922265802219999073
  | _ => 0

def nearQ (i : ℕ) : ℚ := (nearNum i : ℚ) / 10^18

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 9000 in
theorem tight_angles : layout.checkFine center nearQ = true := by decide +kernel

theorem refined (i : ℕ) (hi : i < 14) : |seed.t i - (nearQ i : ℝ)| ≤ 1/10^16 :=
  layout.fine_near stationary valid root_mem tight_angles i hi

end Erdos1045.Stationary.Order14
