module

public import Diameter.Defs
public import Diameter.SecantFamily
public import Diameter.SecantTicks64
import Diameter.BuildGroup0260

/-!
# Integer comparisons for order 64
-/

@[expose] public section

namespace Erdos1045.Secant.Order64

def family : Price.Family 64 where
  W := W
  Z := Z
  cosDigit := cDigit
  sinDigit := sDigit
  lowDigit code i j := priceLowEntry code (pair i j)
  highDigit code i j := priceHighEntry code (pair i j)

noncomputable def priceL (code : ℕ) (i j : Fin 64) : ℝ := L code i j
noncomputable def priceK (code : ℕ) (i j : Fin 64) : ℝ := K code i j

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem basis : family.checkBasis = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 2095104 = true := by decide +kernel

end Erdos1045.Secant.Order64
