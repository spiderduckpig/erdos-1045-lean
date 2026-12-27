module

public import Diameter.Defs
public import Diameter.SecantFamily
public import Diameter.SecantTicks26
import Diameter.BuildAfterStationaryCenter112

/-!
# Integer comparisons for order 26
-/

@[expose] public section

namespace Erdos1045.Secant.Order26

def family : Price.Family 26 where
  W := W
  Z := Z
  cosDigit := cDigit
  sinDigit := sDigit
  lowDigit code i j := digit (Ldigits code) (pair i j)
  highDigit code i j := digit (Kdigits code) (pair i j)

noncomputable def priceL (code : ℕ) (i j : Fin 26) : ℝ := L code i j
noncomputable def priceK (code : ℕ) (i j : Fin 26) : ℝ := K code i j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem basis : family.checkBasis = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem prices_checked : family.checkPrices 240 = true := by decide +kernel

def losing : List ℕ := [224, 112, 368, 232]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
theorem checked_losing : losing.all family.checkPrices = true := by decide +kernel

theorem checked_of_mem {code : ℕ} (hc : code ∈ losing) :
    family.checkPrices code = true :=
  List.all_eq_true.mp checked_losing _ hc

end Erdos1045.Secant.Order26
