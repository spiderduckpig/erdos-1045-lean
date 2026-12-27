module

public import Diameter.FiltersGeo
public import Diameter.FourierAngular
public import Diameter.IntervalAngles
public import Diameter.IntervalLayers
public import Diameter.TailComplete
import Diameter.BuildAfterWordGridRegion

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Real GridAngle

def Ready {m : ℕ} [NeZero m] (s : Fin (2*m) → Bool) (z : Fin (2*m) → ℂ)
    (θ : Fin (2*m) → ℝ) (Y : ZMod (2*m) → ℂ) : Prop :=
  let n := 2*m
  Tail.AntiField (Box.field s) m ∧
  (∀ i, Y (i+m) = Y i) ∧
  (∀ i, Tail.grid θ (i+m) = Tail.grid θ i) ∧
  (∑ i, Real.sin (Tail.grid θ i)) = 0 ∧
  (∀ i, Tail.grid z i = Spectral.w i + Spectral.angleField (Tail.grid θ) i + Y i) ∧
  CrossingData s θ Y (table n).tau (table n).delta ∧
  (∀ p : Tail.Pair (2*m), ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧
    Tail.ratios (Tail.grid z) p ≠ 0 ∧
    ‖Tail.ratios (Tail.grid z) p‖ ≤ (radiusCap n k : ℝ) ∧
    |(Tail.ratios (Tail.grid z) p).arg| ≤ (angleCap n k : ℝ)) ∧
  (∑ p : Tail.Pair (2*m), 2 * Real.log ‖Tail.ratios (Tail.grid z) p‖) =
    Real.log (M (2*m) / ((2*m:ℕ):ℝ)^(2*m))

end Erdos1045.Filters
