module

public import Diameter.SmallConclusion
public import Diameter.SaturationDirectWin
public import Diameter.GraphNearby12
public import Diameter.StationaryDet12
public import Diameter.StationarySlots12
public import Diameter.SmallCert12R99

@[expose] public section

noncomputable section

namespace Erdos1045

open Sine Stationary Stationary.Order12

namespace Small

namespace Cert12R99

theorem winner {z : Fin 12 → ℂ} (p : Chart z)
    (hc : List.ofFn p.c = [1,1,2,1,1,2,1,1,2]) (hz : Optimal z) :
    ∀ i, i < 12 → p.t i = seed.t i := by
  have hp : f.Pinned book seed := ⟨ref_eq,fun _ => rfl,fit,passed,tight⟩
  exact hp.rigidity_direct p hc (nearby_slots p hc) canonical.2.1 hz canonical.1 slots_contact
    stationary_slots 0 1 corner_det corner_left corner_right gradientLeft gradientRight negative

end Cert12R99

end Small

end Erdos1045
