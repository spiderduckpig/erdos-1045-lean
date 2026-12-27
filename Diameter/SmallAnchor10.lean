module

public import Diameter.SmallConclusion
public import Diameter.SmallSliceWin10
public import Diameter.GraphNearby10
public import Diameter.StationaryDet10
public import Diameter.StationarySlots10
public import Diameter.SmallCert10R30
import Diameter.BuildAfterStationarySelected118

@[expose] public section

noncomputable section

namespace Erdos1045

open Sine Stationary Stationary.Order10

namespace Small

namespace Cert10R30

theorem winner {z : Fin 10 → ℂ} (p : Chart z)
    (hc : List.ofFn p.c = [1,1,2,1,1,2,2]) (hz : Optimal z) :
    ∀ i, i < 10 → p.t i = seed.t i := by
  have hp : f.Pinned book seed := ⟨ref_eq,fun _ => rfl,fit,passed,tight⟩
  exact hp.rigidity_slice certified p hc (nearby_slots p hc) canonical.2.1 hz canonical.1 slots_contact
    stationary_slots 0 1 corner_det corner_left corner_right gradientLeft gradientRight negative

end Cert10R30

end Small

end Erdos1045
