module

public import Diameter.GraphNearby
public import Diameter.StationaryBoundary14

/-!
# Closed perturbations at the order-14 stationary root
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Order14

open Finset Real Sine Filter Topology

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem seedOrder : SeedOrder [1,1,1,1,2,1,1,2,1,1,2] seed.σ := by
  rw [seed_slots]
  decide +kernel

theorem nearby_slots {z : Fin 14 → ℂ} (d : Chart z)
    (hc : List.ofFn d.c = [1,1,1,1,2,1,1,2,1,1,2]) :
    ∀ᶠ t : ℕ → ℝ in 𝓝 seed.t, t 0 = 0 → t 14 = π →
      (∑ j ∈ range 11, (-1:ℂ)^j * ray (t (([1,1,1,1,2,1,1,2,1,1,2] : List ℕ).take j).sum)) = 0 →
      ∃ w' : Fin 14 → ℂ, ∃ d' : Chart w', List.ofFn d'.c = [1,1,1,1,2,1,1,2,1,1,2] ∧
        (∀ k, k ≤ 14 → d'.t k = t k) ∧ ∀ i : Fin 14, d'.slotsFn i = slotValue [1,1,1,1,2,1,1,2,1,1,2] t i.val :=
  d.nearby_slots seed hc seed_direct boundary seedOrder slots_lt

end Erdos1045.Stationary.Order14
