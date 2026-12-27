module

public import Diameter.Defs
public import Diameter.SecantFamily
public import Diameter.SecantTicks66
import Diameter.SecantFamily64
import Diameter.BuildAfterStationarySamples40

/-!
# Integer comparisons for order 66
-/

@[expose] public section

namespace Erdos1045.Secant.Order66

def family : Price.Family 66 where
  W := W
  Z := Z
  cosDigit := cDigit
  sinDigit := sDigit
  lowDigit code i j := digit (Ldigits code) (pair i j)
  highDigit code i j := digit (Kdigits code) (pair i j)

noncomputable def priceL (code : ℕ) (i j : Fin 66) : ℝ := L code i j
noncomputable def priceK (code : ℕ) (i j : Fin 66) : ℝ := K code i j

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem basis : family.checkBasis = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 4192256 = true := by decide +kernel

end Erdos1045.Secant.Order66
