module

public import Diameter.Defs
public import Diameter.SecantFamily
public import Diameter.SecantTicks92
import Diameter.BuildGroup0135

/-!
# Integer comparisons for order 92
-/

@[expose] public section

namespace Erdos1045.Secant.Order92

def family : Price.Family 92 where
  W := W
  Z := Z
  cosDigit := cDigit
  sinDigit := sDigit
  lowDigit code i j := priceLowEntry code (pair i j)
  highDigit code i j := priceHighEntry code (pair i j)

noncomputable def priceL (code : ℕ) (i j : Fin 92) : ℝ := L code i j
noncomputable def priceK (code : ℕ) (i j : Fin 92) : ℝ := K code i j

set_option maxRecDepth 18000 in
set_option maxHeartbeats 48000000 in
theorem basis : family.checkBasis = true := by decide +kernel

end Erdos1045.Secant.Order92
