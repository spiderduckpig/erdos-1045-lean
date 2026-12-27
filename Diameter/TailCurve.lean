module

public import Diameter.Defs
public import Diameter.TailBend
public import Diameter.TailMotion
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate Topology

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n]

theorem curve_bounds (hm : n = 2*m) (hn : 128 ≤ n) (θ η : Fin n → ℝ)
    (q : ℝ → Fin n → ℝ) (v u : ZMod n → ℂ) (x a b : ℝ)
    (hθ : Half θ m) (hη : Half η m) (hv : Free v m) (hu : Free u m)
    (hw : √(V (edgeReal (v + x • u))) ≤ 5 / n)
    (hW : V (edgeReal u) = b ^ 2) (hunit : a^2 + b^2 = 1)
    (hq : ContDiffAt ℝ 2 q x) (hqa : ∀ᶠ t in 𝓝 x, AntiField (q t) m)
    (hq₀ : ∀ i, |q x i| ≤ 1.8)
    (hq₁ : Frozen.RMS (deriv q x) 0.35)
    (hq₂ : Frozen.RMS (deriv (deriv q) x) 1.10)
    (hqL : mean (fun i => |deriv (deriv q) x i|) ≤ 0.225)
    (hA : ContDiff ℝ 2 (fun t : ℝ => angular (θ + t • η)))
    (hAng : let A := fun t : ℝ => angular (θ + t • η)
            deriv (deriv (fun t => poly (A t))) x ≤ -2 * a^2 + 0.04 ∧
            Frozen.sizeSq (A x) ≤ 0.063^2 ∧
            (∀ i, ‖A x i‖ ≤ 0.0422) ∧
            Frozen.sizeSq (deriv A x) ≤ 1.52 * a^2 ∧
            Frozen.sizeSq (deriv (deriv A) x) ≤ 0.1^2) :
    CurveBounds (fun t => delta (θ + t • η) (q t) (v + t • u)) x := by
  let A := fun t : ℝ => angular (θ + t • η)
  obtain ⟨hb, hsize, hpeak, hspeed, hacc⟩ := hAng
  have hAt : ContDiffAt ℝ 2 A x := hA.contDiffAt
  have hAx := (slope_near hAt).self_of_nhds
  have hqx := (slope_near hq).self_of_nhds
  have hI : Invariant (deriv A x) m :=
    invariant_deriv (Filter.Eventually.of_forall (fun t => (hθ.line hη t).angular hm)) hAx
  obtain ⟨ha₁, ha₂⟩ := anti_velocity hqa hq
  refine ⟨motion_smooth hAt hq v u,
    delta_peak hm hn (hv.add (hu.smul x)) hw hqa.self_of_nhds hq₀ hpeak,
    delta_size hm hn (hv.add (hu.smul x)) hw hqa.self_of_nhds hq₀ hsize, ?_, ?_,
    poly_bend hm hn hθ hη hv hu hW hunit hq hqa hq₀ hq₁ hqL hAt hb⟩
  · change Frozen.sizeSq (deriv (motion A q v u) x) ≤ _
    rw [(motion_slope hAx hqx v u).deriv]
    exact delta_speed hm hn hu hW hunit ha₁ hq₁ hI hspeed
  · change Frozen.sizeSq (deriv (deriv (motion A q v u)) x) ≤ _
    rw [motion_second hAt hq v u]
    exact delta_accel hm hn ha₂ hq₂ hacc

end Erdos1045.Tail
