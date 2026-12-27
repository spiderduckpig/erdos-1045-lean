module

public import Diameter.Defs
public import Diameter.SecantBoxes16
public import Diameter.SecantWinner16
import Diameter.BuildAfterStationarySelected40

/-!
# Exclusion certificates for the individual order-sixteen words
-/

@[expose] public section

namespace Erdos1045.Secant.Order16

open Price

variable {code : ℕ} {lam : Fin 16 → ℝ} {t : ℝ}

theorem reference_injective (hc : code ∈ losing) :
    Function.Injective (reference (Filters.word 8 code)) :=
  injective_of_ticks (p := 10000000000000000) (q := 1000000000000000)
    (c := Cprice) (s := Sprice) (r := Uprice) (l := Lprice code) (k := Kprice code)
    (checked_of_mem hc) (reference_near hc) regular_near

theorem reference_prices (hc : code ∈ losing) :
    PairTests grid (reference (Filters.word 8 code)) capAngle capLength
      (priceL code) (priceK code) :=
  pairTests (checked_of_mem hc) (reference_near hc) regular_near

theorem exclusion_of_negative (hc : code ∈ losing)
    (hn : SecantMatrix.NegDef (losingMatrix (Filters.word 8 code)
      (reference (Filters.word 8 code)) (priceL code) (priceK code) lam t tau delta)) :
    Exclusion (Filters.word 8 code) (reference (Filters.word 8 code))
      (priceL code) (priceK code) capAngle capLength lam t tau delta :=
  exclusion_of_reference (by decide : 1 < 8) (reference_injective hc) (reference_prices hc) hn

end Erdos1045.Secant.Order16
