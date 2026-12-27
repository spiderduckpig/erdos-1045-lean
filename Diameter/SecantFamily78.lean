module

public import Diameter.Defs
public import Diameter.SecantFamily
public import Diameter.SecantTicks78
import Diameter.SecantFamily76
import Diameter.BuildAfterStationarySamples44

/-!
# Integer comparisons for order 78
-/

@[expose] public section

namespace Erdos1045.Secant.Order78

def family : Price.Family 78 where
  W := W
  Z := Z
  cosDigit := cDigit
  sinDigit := sDigit
  lowDigit code i j := digit (Ldigits code) (pair i j)
  highDigit code i j := digit (Kdigits code) (pair i j)

noncomputable def priceL (code : ℕ) (i j : Fin 78) : ℝ := L code i j
noncomputable def priceK (code : ℕ) (i j : Fin 78) : ℝ := K code i j

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem basis : family.checkBasis = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 67100672 = true := by decide +kernel

end Erdos1045.Secant.Order78
