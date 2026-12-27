module

public import Diameter.WordBranch
public import Diameter.ConvexChartPath
import Diameter.BuildAfterSaturationSine

/-!
# Endpoint maximality on the implicitly solved chart
-/

@[expose] public section

namespace Erdos1045.Word

open Tail EvenContact
open Secant (center)

variable {m : ℕ} [NeZero m] {z : Fin (2 * m) → ℂ} {s : Fin (2 * m) → Bool}
  {X : ZMod (2 * m) → ℂ} {θ : ℝ → Fin (2 * m) → ℝ}
  {v : ℝ → ZMod (2 * m) → ℂ} {a : ℝ}

theorem solved_localMax (hn : 128 ≤ 2 * m) (hz : Optimal z) (ha : Anti s)
    (hc : Contacts s z) (ht : θ a = rephase (matchDirection z))
    (hs : Split (rotated (matchDirection z) (grid (center z))) X (v a) m)
    (hq : ∀ i, |radial (rotated (matchDirection z) (grid (center z))) i| ≤ 1.8)
    (hd : Data m (θ a) (v a)) (hθc : ContDiffAt ℝ 2 θ a) (hvc : ContDiffAt ℝ 2 v a)
    (hθ : ∀ t, Half (θ t) m) (hv : ∀ t, Free (v t) m) :
    IsLocalMax (fun t => ∑ p,
      2 * Real.log ‖1 + delta (θ t) (solve s (θ t) (v t)) (v t) p‖) a := by
  have hsol : solve s (θ a) (v a) =
      radial (rotated (matchDirection z) (grid (center z))) := by
    rw [ht]
    exact (original_solve hc hs (ht ▸ hd) hq).symm
  exact localMax_delta (q := fun t => solve s (θ t) (v t)) (by omega) hz hc ht hs hsol
    hθc.continuousAt (hd.smooth s hθc hvc).continuousAt hvc.continuousAt
    (hd.eventually_contacts s ha hθc hvc hθ hv)

end Erdos1045.Word
