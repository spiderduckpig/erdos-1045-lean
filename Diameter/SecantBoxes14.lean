module

public import Diameter.Defs
public import Diameter.SecantBoxes
public import Diameter.SecantFamily14
public import Diameter.FiltersWord
import Diameter.SecantGap12
import Diameter.BuildAfterSecantFamily120Part01

/-!
# Certified rational vertex boxes for the 8 exclusion references
-/

@[expose] public section

namespace Erdos1045.Secant.Order14

open Price ReferenceBoxes

def box (code : ℕ) (i : Fin 14) : CQI := (Z code i).box scale

def transBox (code : ℕ) (i : Fin 7) : QI :=
  (transversePart (Filters.word 7 code) 40 i).round (10^22)

def checkVertices (code : ℕ) : Bool :=
  (List.finRange 14).all fun i ↦
    withinVertex scale (Z code i) (vertex (Filters.word 7 code) 40 i)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem away : (SecantMatrix.Enclosure.Regular.eps 7 40).Away := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
theorem vertices_checked : losing.all checkVertices = true := by decide +kernel

variable {code : ℕ}

theorem reference_near (hc : code ∈ losing) (i : Fin 14) :
    (Z code i).Near (scale * reference (Filters.word 7 code) i) 1 := by
  have hv := List.all_eq_true.mp vertices_checked _ hc
  exact withinVertex_sound (List.all_eq_true.mp hv i (List.mem_finRange _))
    (vertex_holds away i)

theorem box_holds (hc : code ∈ losing) (i : Fin 14) :
    (box code i).Holds (reference (Filters.word 7 code) i) :=
  Tick.box_holds (by decide : 0 < scale) (reference_near hc i)

theorem transBox_holds (code : ℕ) (i : Fin 7) :
    (transBox code i).Holds (transverse mid (epsilon 7) (reference (Filters.word 7 code)) i) := by
  rw [reference, transverse_lift (by decide : 1 < 7)]
  exact (transversePart_holds away i).round _ (by decide)

end Erdos1045.Secant.Order14
