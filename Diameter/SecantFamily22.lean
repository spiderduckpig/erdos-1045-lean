module

public import Diameter.Defs
public import Diameter.SecantFamily
public import Diameter.SecantTicks22
import Diameter.BuildAfterStationarySamples36Part01

/-!
# Integer comparisons for order 22
-/

@[expose] public section

namespace Erdos1045.Secant.Order22

def family : Price.Family 22 where
  W := W
  Z := Z
  cosDigit := cDigit
  sinDigit := sDigit
  lowDigit code i j := digit (Ldigits code) (pair i j)
  highDigit code i j := digit (Kdigits code) (pair i j)

noncomputable def priceL (code : ℕ) (i j : Fin 22) : ℝ := L code i j
noncomputable def priceK (code : ℕ) (i j : Fin 22) : ℝ := K code i j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem basis : family.checkBasis = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem prices_checked : family.checkPrices 112 = true := by decide +kernel

def losing : List ℕ := [56, 184, 104, 216, 48, 88, 92, 52, 24, 80, 40, 32, 12, 16]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
theorem checked_losing : losing.all family.checkPrices = true := by decide +kernel

theorem checked_of_mem {code : ℕ} (hc : code ∈ losing) :
    family.checkPrices code = true :=
  List.all_eq_true.mp checked_losing _ hc

end Erdos1045.Secant.Order22
