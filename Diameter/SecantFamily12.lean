module

public import Diameter.Defs
public import Diameter.SecantFamily
public import Diameter.SecantLosing12
import Diameter.BuildAfterSecantTicks94

/-!
# Integer comparisons for order 12
-/

@[expose] public section

namespace Erdos1045.Secant.Order12

def family : Price.Family 12 where
  W := W
  Z := Z
  cosDigit := cDigit
  sinDigit := sDigit
  lowDigit code i j := digit (Ldigits code) (pair i j)
  highDigit code i j := digit (Kdigits code) (pair i j)

noncomputable def priceL (code : ℕ) (i j : Fin 12) : ℝ := L code i j
noncomputable def priceK (code : ℕ) (i j : Fin 12) : ℝ := K code i j

noncomputable def capAngle (i j : Fin 12) : ℝ := B i j
noncomputable def capLength (i j : Fin 12) : ℝ := U i j

end Erdos1045.Secant.Order12
