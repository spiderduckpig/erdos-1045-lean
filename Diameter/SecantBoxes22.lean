module

public import Diameter.SecantBoxes22Part02
import Diameter.BuildAfterMatrixRoot100Part3

@[expose] public section

namespace Erdos1045.Secant.Order22

open Price

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem boxBatch2 : List.all [12, 16] checkVertices = true := by decide +kernel

theorem vertices_checked : losing.all checkVertices = true := by
  have he : losing = [56, 184, 104, 216, 48, 88] ++ [92, 52, 24, 80, 40, 32] ++ [12, 16] := by decide +kernel
  rw [he]
  simp only [List.all_append, boxBatch0, boxBatch1, boxBatch2, Bool.and_true]

variable {code : ℕ}

theorem checked_vertices (hc : code ∈ losing) :
    Family.checkVertices (m := 11) family 40 code = true :=
  List.all_eq_true.mp vertices_checked _ hc

theorem reference_near (hc : code ∈ losing) (i : Fin 22) :
    (Z code i).Near (scale * reference (Filters.word 11 code) i) 1 :=
  Family.near away (checked_vertices hc) i

theorem box_holds (hc : code ∈ losing) (i : Fin 22) :
    (box code i).Holds (reference (Filters.word 11 code) i) :=
  Family.box_holds away (checked_vertices hc) i

theorem transBox_holds (code : ℕ) (i : Fin 11) :
    (transBox code i).Holds
      (transverse mid (epsilon 11) (reference (Filters.word 11 code)) i) :=
  Family.transverseBox_holds away (by decide) code i

theorem reference_injective (hc : code ∈ losing) :
    Function.Injective (reference (Filters.word 11 code)) :=
  Family.injective basis (checked_of_mem hc) (reference_near hc)

theorem reference_prices (hc : code ∈ losing) :
    PairTests grid (reference (Filters.word 11 code)) Family.B Family.U
      (priceL code) (priceK code) :=
  Family.prices basis (checked_of_mem hc) (reference_near hc)

theorem exclusion_of_negative {lam : Fin 22 → ℝ} {t : ℝ} (hc : code ∈ losing)
    (hn : SecantMatrix.NegDef (losingMatrix (Filters.word 11 code)
      (reference (Filters.word 11 code)) (priceL code) (priceK code) lam t tau delta)) :
    Exclusion (Filters.word 11 code) (reference (Filters.word 11 code))
      (priceL code) (priceK code) Family.B Family.U lam t tau delta :=
  Family.exclusion away (checked_vertices hc) basis (checked_of_mem hc) (by decide) hn

end Erdos1045.Secant.Order22
