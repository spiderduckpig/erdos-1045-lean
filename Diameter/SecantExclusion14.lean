module

public import Diameter.Defs
public import Diameter.SecantBoxes14
public import Diameter.SecantRootPrices14
import Diameter.BuildAfterSecantLow12

/-!
# Exclusion certificates for the individual order-14 words
-/

@[expose] public section

namespace Erdos1045.Secant.Order14

open Price

variable {code : ℕ} {lam : Fin 14 → ℝ} {t : ℝ}

theorem reference_injective (hc : code ∈ losing) :
    Function.Injective (reference (Filters.word 7 code)) :=
  injective_of_ticks (p := 10000000000000000) (q := 1000000000000000)
    (c := Cprice) (s := Sprice) (r := Uprice) (l := Lprice code) (k := Kprice code)
    (checked_of_mem hc) (reference_near hc) regular_near

theorem reference_prices (hc : code ∈ losing) :
    PairTests grid (reference (Filters.word 7 code)) capAngle capLength
      (priceL code) (priceK code) :=
  pairTests (checked_of_mem hc) (reference_near hc) regular_near

theorem exclusion_of_negative (hc : code ∈ losing)
    (hn : SecantMatrix.NegDef (losingMatrix (Filters.word 7 code)
      (reference (Filters.word 7 code)) (priceL code) (priceK code) lam t tau delta)) :
    Exclusion (Filters.word 7 code) (reference (Filters.word 7 code))
      (priceL code) (priceK code) capAngle capLength lam t tau delta :=
  exclusion_of_reference (by decide : 1 < 7) (reference_injective hc) (reference_prices hc) hn

end Erdos1045.Secant.Order14
