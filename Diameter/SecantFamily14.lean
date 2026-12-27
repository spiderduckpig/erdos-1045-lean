module

public import Diameter.Defs
public import Diameter.SecantFamily
public import Diameter.SecantLosing14
import Diameter.BuildAfterGraphPositive

/-!
# Integer comparisons for order 14
-/

@[expose] public section

namespace Erdos1045.Secant.Order14

def family : Price.Family 14 where
  W := W
  Z := Z
  cosDigit := cDigit
  sinDigit := sDigit
  lowDigit code i j := digit (Ldigits code) (pair i j)
  highDigit code i j := digit (Kdigits code) (pair i j)

noncomputable def priceL (code : ℕ) (i j : Fin 14) : ℝ := L code i j
noncomputable def priceK (code : ℕ) (i j : Fin 14) : ℝ := K code i j

noncomputable def capAngle (i j : Fin 14) : ℝ := B i j
noncomputable def capLength (i j : Fin 14) : ℝ := U i j

end Erdos1045.Secant.Order14
