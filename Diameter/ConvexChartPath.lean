module

public import Diameter.ConvexChart
public import Diameter.EvenContactAnti

@[expose] public section

noncomputable section

namespace Erdos1045.EvenContact

open Filter Topology
open Tail (positions)

variable {m : ℕ} [NeZero m]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {θ : X → Fin (2*m) → ℝ} {v : X → ZMod (2*m) → ℂ} {t : X}

/-- Along the local branch the equations preserve every prescribed diameter. -/
theorem Data.eventually_contacts (hd : Data m (θ t) (v t)) (s : Fin (2*m) → Bool)
    (hanti : Word.Anti s) (hθ : ContDiffAt ℝ 2 θ t) (hv : ContDiffAt ℝ 2 v t)
    (hθhalf : ∀ u, Tail.Half (θ u) m) (hvfree : ∀ u, Tail.Free (v u) m) :
    ∀ᶠ u in 𝓝 t, ∀ i j, Word.Adj s i j →
      ‖(positions (θ u) (solve s (θ u) (v u)) (v u) ∘ ZMod.finEquiv _) i -
        (positions (θ u) (solve s (θ u) (v u)) (v u) ∘ ZMod.finEquiv _) j‖ = 2 := by
  have h₁ := hd.eventually_anti s hanti hθ hv hθhalf hvfree
  have h₂ := hd.eventually_eq s hθ hv
  have h₃ := hd.eventually_E s hθ hv
  exact (h₁.and (h₂.and h₃)).mono fun u hu =>
    positions_contacts (le_trans (by decide : 3 ≤ 128) hd.hn) (hθhalf u) (hvfree u)
      hu.1 hu.2.1 hu.2.2

end Erdos1045.EvenContact

