module

public import Diameter.Defs
public import Diameter.SecantFamily
public import Diameter.SecantTicks20
import Diameter.BuildAfterSecantFamily18

/-!
# Integer comparisons for order 20
-/

@[expose] public section

namespace Erdos1045.Secant.Order20

def family : Price.Family 20 where
  W := W
  Z := Z
  cosDigit := cDigit
  sinDigit := sDigit
  lowDigit code i j := digit (Ldigits code) (pair i j)
  highDigit code i j := digit (Kdigits code) (pair i j)

noncomputable def priceL (code : ℕ) (i j : Fin 20) : ℝ := L code i j
noncomputable def priceK (code : ℕ) (i j : Fin 20) : ℝ := K code i j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem basis : family.checkBasis = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem prices_checked : family.checkPrices 56 = true := by decide +kernel

def losing : List ℕ := [48, 88, 24, 52, 100, 92, 204, 44, 40, 76, 178, 172, 84, 72, 148, 82, 12, 36, 20, 68, 170, 146, 16, 74, 42, 38, 34, 8, 18, 10, 4, 2, 0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
theorem checked_losing : losing.all family.checkPrices = true := by decide +kernel

theorem checked_of_mem {code : ℕ} (hc : code ∈ losing) :
    family.checkPrices code = true :=
  List.all_eq_true.mp checked_losing _ hc

end Erdos1045.Secant.Order20
