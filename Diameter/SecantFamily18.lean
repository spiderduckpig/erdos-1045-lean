module

public import Diameter.Defs
public import Diameter.SecantFamily
public import Diameter.SecantTicks18
import Diameter.BuildAfterIntervalWitness

/-!
# Integer comparisons for order 18
-/

@[expose] public section

namespace Erdos1045.Secant.Order18

def family : Price.Family 18 where
  W := W
  Z := Z
  cosDigit := cDigit
  sinDigit := sDigit
  lowDigit code i j := digit (Ldigits code) (pair i j)
  highDigit code i j := digit (Kdigits code) (pair i j)

noncomputable def priceL (code : ℕ) (i j : Fin 18) : ℝ := L code i j
noncomputable def priceK (code : ℕ) (i j : Fin 18) : ℝ := K code i j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem basis : family.checkBasis = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem prices_checked : family.checkPrices 56 = true := by decide +kernel

def losing : List ℕ := [24, 52, 44, 76, 40, 12, 84, 20, 82, 36, 16, 42, 74, 38, 170, 34, 8, 18, 10, 4, 2, 0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
theorem checked_losing : losing.all family.checkPrices = true := by decide +kernel

theorem checked_of_mem {code : ℕ} (hc : code ∈ losing) :
    family.checkPrices code = true :=
  List.all_eq_true.mp checked_losing _ hc

end Erdos1045.Secant.Order18
