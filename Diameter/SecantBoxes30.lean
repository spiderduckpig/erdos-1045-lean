module

public import Diameter.Defs
public import Diameter.SecantFamily30
public import Diameter.SecantFamilyReference
import Diameter.SecantGap28

/-!
# Exact geometric and scalar inputs for the order-30 exclusions
-/

@[expose] public section

namespace Erdos1045.Secant.Order30

open Price

def box (code : ℕ) (i : Fin 30) : CQI := (Z code i).box scale

def transBox (code : ℕ) (i : Fin 15) : QI :=
  Family.transverseBox 40 code i

def checkVertices (code : ℕ) : Bool :=
  Family.checkVertices (m := 15) family 40 code

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem away : (SecantMatrix.Enclosure.Regular.eps 15 40).Away := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem boxBatch0 : List.all [480, 240] checkVertices = true := by decide +kernel

theorem vertices_checked : losing.all checkVertices = true := by
  have he : losing = [480, 240] := by decide +kernel
  rw [he]
  simp only [List.all_append, boxBatch0, Bool.and_true]

variable {code : ℕ}

theorem checked_vertices (hc : code ∈ losing) :
    Family.checkVertices (m := 15) family 40 code = true :=
  List.all_eq_true.mp vertices_checked _ hc

theorem reference_near (hc : code ∈ losing) (i : Fin 30) :
    (Z code i).Near (scale * reference (Filters.word 15 code) i) 1 :=
  Family.near away (checked_vertices hc) i

theorem box_holds (hc : code ∈ losing) (i : Fin 30) :
    (box code i).Holds (reference (Filters.word 15 code) i) :=
  Family.box_holds away (checked_vertices hc) i

theorem transBox_holds (code : ℕ) (i : Fin 15) :
    (transBox code i).Holds
      (transverse mid (epsilon 15) (reference (Filters.word 15 code)) i) :=
  Family.transverseBox_holds away (by decide) code i

theorem reference_injective (hc : code ∈ losing) :
    Function.Injective (reference (Filters.word 15 code)) :=
  Family.injective basis (checked_of_mem hc) (reference_near hc)

theorem reference_prices (hc : code ∈ losing) :
    PairTests grid (reference (Filters.word 15 code)) Family.B Family.U
      (priceL code) (priceK code) :=
  Family.prices basis (checked_of_mem hc) (reference_near hc)

theorem exclusion_of_negative {lam : Fin 30 → ℝ} {t : ℝ} (hc : code ∈ losing)
    (hn : SecantMatrix.NegDef (losingMatrix (Filters.word 15 code)
      (reference (Filters.word 15 code)) (priceL code) (priceK code) lam t tau delta)) :
    Exclusion (Filters.word 15 code) (reference (Filters.word 15 code))
      (priceL code) (priceK code) Family.B Family.U lam t tau delta :=
  Family.exclusion away (checked_vertices hc) basis (checked_of_mem hc) (by decide) hn

end Erdos1045.Secant.Order30
