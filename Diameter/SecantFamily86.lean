module

public import Diameter.Defs
public import Diameter.SecantFamily
public import Diameter.SecantTicks86
import Diameter.SecantFamily84

/-!
# Integer comparisons for order 86
-/

@[expose] public section

namespace Erdos1045.Secant.Order86

def family : Price.Family 86 where
  W := W
  Z := Z
  cosDigit := cDigit
  sinDigit := sDigit
  lowDigit code i j := digit (Ldigits code) (pair i j)
  highDigit code i j := digit (Kdigits code) (pair i j)

noncomputable def priceL (code : ℕ) (i j : Fin 86) : ℝ := L code i j
noncomputable def priceK (code : ℕ) (i j : Fin 86) : ℝ := K code i j

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem basis : family.checkBasis = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 268419072 = true := by decide +kernel

end Erdos1045.Secant.Order86
