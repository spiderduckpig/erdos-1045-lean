module

public import Diameter.SecantBoxes16Part01
import Diameter.BuildGroup0057

@[expose] public section

namespace Erdos1045.Secant.Order16

open Price ReferenceBoxes

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 12000 in
private theorem boxBatch1 : List.all [18, 10, 4, 2, 0] checkVertices = true := by decide +kernel

theorem vertices_checked : losing.all checkVertices = true := by
  have he : losing = [12, 44, 20, 36, 42, 8] ++ [18, 10, 4, 2, 0] := by decide +kernel
  rw [he]
  simp only [List.all_append, boxBatch0, boxBatch1, Bool.and_true]

variable {code : ℕ}

theorem reference_near (hc : code ∈ losing) (i : Fin 16) :
    (Z code i).Near (scale * reference (Filters.word 8 code) i) 1 := by
  have hv := List.all_eq_true.mp vertices_checked _ hc
  exact withinVertex_sound (List.all_eq_true.mp hv i (List.mem_finRange _))
    (vertex_holds away i)

theorem box_holds (hc : code ∈ losing) (i : Fin 16) :
    (box code i).Holds (reference (Filters.word 8 code) i) :=
  Tick.box_holds (by decide : 0 < scale) (reference_near hc i)

theorem transBox_holds (code : ℕ) (i : Fin 8) :
    (transBox code i).Holds (transverse mid (epsilon 8) (reference (Filters.word 8 code)) i) := by
  rw [reference, transverse_lift (by decide : 1 < 8)]
  exact (transversePart_holds away i).round _ (by decide)

end Erdos1045.Secant.Order16
