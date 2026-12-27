module

public import Diameter.Defs
public import Diameter.SecantFamily
public import Diameter.SecantTicks46
import Diameter.SecantFamily44

/-!
# Integer comparisons for order 46
-/

@[expose] public section

namespace Erdos1045.Secant.Order46

def family : Price.Family 46 where
  W := W
  Z := Z
  cosDigit := cDigit
  sinDigit := sDigit
  lowDigit code i j := digit (Ldigits code) (pair i j)
  highDigit code i j := digit (Kdigits code) (pair i j)

noncomputable def priceL (code : ℕ) (i j : Fin 46) : ℝ := L code i j
noncomputable def priceK (code : ℕ) (i j : Fin 46) : ℝ := K code i j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem basis : family.checkBasis = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem prices_checked : family.checkPrices 32512 = true := by decide +kernel

end Erdos1045.Secant.Order46
