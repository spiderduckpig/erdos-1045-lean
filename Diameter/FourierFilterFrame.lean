module

public import Diameter.FourierFilter
public import Diameter.FourierAngular
public import Diameter.FiltersSector

/-!
# A half-turn frame relative to a prescribed radial reference
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Finset Tail Spectral Real

variable {n m : ℕ} [NeZero n] {θ : ZMod n → ℝ} {X U : ZMod n → ℂ}

def refFrame (hm : n = 2*m) (hp : ∀ i, θ (i+m) = θ i)
    (hx : ∀ i, X (i+m) = X i) (hu : ∀ i, U (i+m) = U i) :
    Frozen.Frame (Pair n) where
  X := ratios X
  U := ratios U
  Z := ratios (angleField θ)
  flip := pairShift m
  forced := ratios_half hm hx
  free := ratios_half hm hu
  angle := fun p ↦ by
    have ha (i : ZMod n) : angleField θ (i+m) = -angleField θ i := by
      rw [angleField, angleField, w_add, w_half hm, hp]
      ring
    rw [ratios_shift, chord_anti hm ha]
    rfl

theorem ref_linear (hm : n = 2*m) (hp : ∀ i, θ (i+m) = θ i)
    (hx : ∀ i, X (i+m) = X i) (hu : ∀ i, U (i+m) = U i) :
    (refFrame hm hp hx hu).linear = ∑ a, ∑ i, (chord (angleField θ) a i).re := by
  change (∑ p, 2 * (ratios (angleField θ) p).re) = _
  rw [← Finset.mul_sum, sum_ratios _ Complex.re Complex.zero_re]
  ring

theorem ref_sum (hm : n = 2*m) (hp : ∀ i, θ (i+m) = θ i)
    (hx : ∀ i, X (i+m) = X i) (hu : ∀ i, U (i+m) = U i) (p : Pair n) :
    let F := refFrame hm hp hx hu
    1 + F.X p + (F.Z p + F.U p) = ratios (fun i ↦ w i + angleField θ i + (X i + U i)) p := by
  simp only [refFrame, ratios, chord_add, chord_w (pair_ne_zero p)]
  ring

theorem ref_model (hn : 6 ≤ n) (hm : n = 2*m) (hp : ∀ i, θ (i+m) = θ i)
    {f : Fin n → ℝ} (ha : AntiField f m) (hu : ∀ i, U (i+m) = U i) :
    let F := refFrame hm hp (completion hm (by omega) ha).1 hu
    F.model - 2 * F.cross = Box.V f + mean (fun i ↦ Box.T f i * radial U i) :=
  model_cross hn hm ha hu

end Erdos1045.Filters
