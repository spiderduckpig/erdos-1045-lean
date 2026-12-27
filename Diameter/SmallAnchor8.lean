module

public import Diameter.SmallSliceWin10

public import Diameter.SmallConclusion
public import Diameter.SmallWin
public import Diameter.GraphNearby8
public import Diameter.StationaryDet8
public import Diameter.StationarySlots8
public import Diameter.SmallCert8R8

@[expose] public section

noncomputable section

namespace Erdos1045

open Sine Stationary Stationary.Order8

namespace Small

namespace Cert8R8

theorem winner {z : Fin 8 → ℂ} (p : Chart z)
    (hc : List.ofFn p.c = [1,1,2,2,2]) (hz : Optimal z) :
    ∀ i, i < 8 → p.t i = seed.t i := by
  have hp : f.Pinned book seed := ⟨ref_eq,fun _ => rfl,fit,passed,tight⟩
  exact hp.rigidity_slice certified p hc (nearby_slots p hc) canonical.2.1 hz canonical.1 slots_contact
    stationary_slots 0 1 corner_det corner_left corner_right gradientLeft gradientRight negative

end Cert8R8

end Small

end Erdos1045
