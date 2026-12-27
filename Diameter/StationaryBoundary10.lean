module

public import Diameter.StationaryBoundary
public import Diameter.StationarySlots10

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Order10

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem boundary : BoundaryOrder (points root) :=
  Grid.boundary_of_check root_mem (by decide +kernel)

theorem slots_lt (i j : Fin 10) (h : Sine.Contact [1, 1, 2, 1, 1, 2, 2] i.val j.val = false) :
    ‖seed.slotsFn i - seed.slotsFn j‖ < 1 :=
  slots_lt_of_contact seed canonical.1 i j (slots_contact i j) h

end Erdos1045.Stationary.Order10
