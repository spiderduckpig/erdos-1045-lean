module

public import Diameter.Defs
public import Diameter.SecantFamily
public import Diameter.SecantTicks62
import Diameter.SecantFamily60
import Diameter.BuildAfterMatrixRoot38

/-!
# Integer comparisons for order 62
-/

@[expose] public section

namespace Erdos1045.Secant.Order62

def family : Price.Family 62 where
  W := W
  Z := Z
  cosDigit := cDigit
  sinDigit := sDigit
  lowDigit code i j := digit (Ldigits code) (pair i j)
  highDigit code i j := digit (Kdigits code) (pair i j)

noncomputable def priceL (code : ℕ) (i j : Fin 62) : ℝ := L code i j
noncomputable def priceK (code : ℕ) (i j : Fin 62) : ℝ := K code i j

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem basis : family.checkBasis = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem prices_checked : family.checkPrices 1047552 = true := by decide +kernel

end Erdos1045.Secant.Order62
