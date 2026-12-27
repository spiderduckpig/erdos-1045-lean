module

public import Diameter.MatrixCheck
import Diameter.BuildAfterRegularGridTests

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser32

/-- One rational multiplier per contact, in the order of the word endpoints. -/
def multipliers : ℕ → ℕ
  | 960 => 0x8048cab6bab6df468076b3ac48c43bd18082d36374eef8db807a193e70760fcb805d6c8d8cb4da018021c2ef592c975080788592bc1c93b280a75da416edeca280a75da416edeca280788592bc1c93b28021c2ef592c9750805d6c8d8cb4da01807a193e70760fcb8082d36374eef8db8076b3ac48c43bd18048cab6bab6df4683ecb30b8edd042d83d07a163c012a3983cf2bc32517444f83e2124a34ac3bba840e3fcb4233abba8400a8baf0911b0083bdecbd64ec767283a68535792199b683bdecbd64ec76728400a8baf0911b00840e3fcb4233abba83e2124a34ac3bba83cf2bc32517444f83d07a163c012a3983ecb30b8edd042d8401742c5090643e
  | 480 => 0x8027a61180eb147180576423fc5125f780694cc56b126c81806b36019e8f8e1e806090258296d9138046d3a3ee7e5012801129613f442b238081529acfca194f80a7755c4b217162809ebbd7b9c5f5de806807c489635aae80384e00b14944158076ec10cce0bdd08091ae16484d79388090325339c5460f80681448d43bce41840ced00b8e773b683ece544bcde220683e352df131e739c83e7ce68a7669e3183f9ea423296fc0684213075ccc8b74b8402b82a0ab5c1d183b8edb4690bf84a83aacc944e7efff383cb07784e17d73783ff5d6b8a4eef0b83f6d5494275148983c9aca039a57d4d83bc7c1c30e5261783d0671d4dd653028402567b570325df
  | _ => 0

def lamQ (code : ℕ) (i : Fin 32) : ℚ :=
  (signedDigit 64 (multipliers code) i.val : ℚ) / 10^16

noncomputable def lam (code : ℕ) (i : Fin 32) : ℝ := lamQ code i

/-- Upper bounds required for the logarithmic differences at the references. -/
def gap : ℕ → ℚ
  | 960 => -120141341643801 / 10^16
  | 480 => -209975764235778 / 10^16
  | _ => 0

end Erdos1045.SecantMatrix.Loser32
