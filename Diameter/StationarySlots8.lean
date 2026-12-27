module

public import Diameter.GraphPairDefs
public import Diameter.StationarySlots
public import Diameter.StationarySmall
public import Diameter.StationarySine8
import Diameter.BuildAfterWordRegion16

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Order8

theorem stationary_slots (v : Fin 8 → ℂ)
    (hv : ∀ i j, ‖seed.slotsFn i - seed.slotsFn j‖ = 1 →
      ((v i - v j) / (seed.slotsFn i - seed.slotsFn j)).re = 0) :
    (∑ i, ∑ j ∈ Finset.Iio i, ((v i - v j) / (seed.slotsFn i - seed.slotsFn j)).re) = 0 :=
  stationary_slots_of_linear seed seed_direct linear (contact_eq_two stationary) v hv

theorem slots_incident (i j : Fin 8) :
    ‖seed.slotsFn i - seed.slotsFn j‖ = 1 ↔ Incident edges (slots i) (slots j) :=
  (slots_contact_iff seed seed_direct i j).trans
    ((certificate.geometry nearby slack root_mem stationary).2.2 _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem contact_checked :
    ∀ i j : Fin 8, Incident edges (slots i) (slots j) ↔ Sine.Contact [1, 1, 2, 2, 2] i.val j.val = true := by
  unfold Incident
  decide +kernel

theorem slots_contact (i j : Fin 8) :
    ‖seed.slotsFn i - seed.slotsFn j‖ = 1 ↔ Sine.Contact [1, 1, 2, 2, 2] i.val j.val = true :=
  (slots_incident i j).trans (contact_checked i j)

end Erdos1045.Stationary.Order8
