module

public import Diameter.SmallConclusion
public import Diameter.SmallSliceWin
public import Diameter.GraphNearby14
public import Diameter.StationaryDet14
public import Diameter.StationarySlots14
public import Diameter.SmallCert14R321

@[expose] public section

noncomputable section

namespace Erdos1045

open Sine Stationary Stationary.Order14

namespace Small

namespace Cert14R321

theorem winner {z : Fin 14 → ℂ} (p : Chart z)
    (hc : List.ofFn p.c = [1,1,1,1,2,1,1,2,1,1,2]) (hz : Optimal z) :
    ∀ i, i < 14 → p.t i = seed.t i := by
  have hp : f.QPinned book seed := ⟨ref_eq,fun _ => rfl,fit,passed,tight⟩
  exact hp.rigidity_slice certified p hc (nearby_slots p hc) canonical.2.1 hz canonical.1 slots_contact
    stationary_slots 0 1 corner_det corner_left corner_right gradientLeft gradientRight negative

end Cert14R321

end Small

end Erdos1045
