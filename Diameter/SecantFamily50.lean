module

public import Diameter.Defs
public import Diameter.SecantFamily
public import Diameter.SecantTicks50
import Diameter.BuildGroup0343

/-!
# Integer comparisons for order 50
-/

@[expose] public section

namespace Erdos1045.Secant.Order50

def family : Price.Family 50 where
  W := W
  Z := Z
  cosDigit := cDigit
  sinDigit := sDigit
  lowDigit code i j := digit (Ldigits code) (pair i j)
  highDigit code i j := digit (Kdigits code) (pair i j)

noncomputable def priceL (code : ℕ) (i j : Fin 50) : ℝ := L code i j
noncomputable def priceK (code : ℕ) (i j : Fin 50) : ℝ := K code i j

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem basis : family.checkBasis = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 65280 = true := by decide +kernel

end Erdos1045.Secant.Order50
