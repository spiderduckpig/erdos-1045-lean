module

public import Diameter.FiltersSlot
public import Diameter.FrozenSlot
public import Diameter.TailFrame

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Real Tail

variable {n : ℕ} [NeZero n]

def polarity (s : Fin n → Bool) (i : Fin n) : ℝ :=
  if s i then 1 else -1

def vertical (s : Fin n → Bool) (θ : Fin n → ℝ) (Y : ZMod n → ℂ) (i : Fin n) : ℝ :=
  polarity s i * transverse Y i - omegaField (fun j => 1-cos (θ j)) i

structure CrossingData (s : Fin n → Bool) (θ : Fin n → ℝ) (Y : ZMod n → ℂ)
    (τ δ : ℝ) : Prop where
  turn : ∀ i, |θ i| ≤ τ
  actual : ∀ i, ∃ χ : ℝ,
    |θ i - χ| ≤ δ ∧ |θ (i+1) - χ| ≤ δ ∧
    2*sin χ = cos (π/n)*(sin (θ i)+sin (θ (i+1))) + Frozen.eps n * vertical s θ Y i ∧
    Frozen.eps n * (polarity s i * (radial Y i - Box.field s i) -
      omegaField (fun j => sin (θ j)) i) = residual (θ i) (θ (i+1)) χ (cos (π/n))

end Erdos1045.Filters
