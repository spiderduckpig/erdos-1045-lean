module

public import Diameter.Defs
public import Diameter.TailLine
public import Diameter.TailSizes
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Diameter.BuildGroup0367

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate Topology

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n] {x a b : ℝ} {θ η : Fin n → ℝ} {u v : ZMod n → ℂ}
  {q : ℝ → Fin n → ℝ} {A D : ℝ → Pair n → ℂ}

theorem poly_smooth (h : ContDiffAt ℝ 2 A x) :
    ContDiffAt ℝ 2 (fun t => poly (A t)) x := by
  unfold poly
  refine ContDiffAt.sum fun i _ => ?_
  have hi := contDiffAt_pi.mp h i
  exact (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.fun_comp x hi)).sub
    (Complex.reCLM.contDiff.contDiffAt.fun_comp x (hi.pow 2))

theorem bend_eq
    (he : ∀ᶠ t in 𝓝 x, poly (D t) =
      poly (A t) + (Box.V (q t) - Box.V (transverse (v + t • u))))
    (hA : ContDiffAt ℝ 2 A x) (hq : ContDiffAt ℝ 2 q x) :
    deriv (deriv (fun t => poly (D t))) x =
      deriv (deriv (fun t => poly (A t))) x +
      (modelBend (q x) (deriv q x) (deriv (deriv q) x) - 2 * Box.V (transverse u)) := by
  let P := fun t => poly (A t)
  let W := fun t : ℝ => transverse (v + t • u)
  have hp : ContDiffAt ℝ 2 P x := poly_smooth hA
  have ht : deriv (fun t => poly (D t)) =ᶠ[𝓝 x]
      (fun y => deriv P y + (modelSlope (q y) (deriv q y) - modelSlope (W y) (transverse u))) := by
    refine ((he.eventually_nhds.and (slope_near hp)).and (slope_near hq)).mono fun y hy => ?_
    have hv := V_derivative (free_curve_deriv v u y)
    have h := hy.1.2.fun_add ((V_derivative hy.2).fun_sub hv)
    exact (h.congr_of_eventuallyEq hy.1.1).deriv
  have hv : HasDerivAt (fun t => modelSlope (W t) (transverse u))
      (2 * Box.V (transverse u)) x := by
    have h := V_slope_derivative (q := W) (dq := fun _ => transverse u)
      (free_curve_deriv v u x) (hasDerivAt_const x _)
    simpa only [modelBend, modelSlope, Box.pair, Pi.zero_apply, zero_mul, sum_const_zero,
      mul_zero, add_zero] using h
  have hq' := V_slope_derivative (slope_near hq).self_of_nhds (slope_slope hq)
  rw [ht.deriv_eq]
  exact ((slope_slope hp).fun_add (hq'.fun_sub hv)).deriv

theorem poly_bend (hm : n = 2*m) (hn : 128 ≤ n)
    (hθ : Half θ m) (hη : Half η m) (hv : Free v m) (hu : Free u m)
    (hW : V (edgeReal u) = b^2) (hunit : a^2 + b^2 = 1)
    (hq : ContDiffAt ℝ 2 q x) (hqa : ∀ᶠ t in 𝓝 x, AntiField (q t) m)
    (hq₀ : ∀ i, |q x i| ≤ 1.8) (hq₁ : Frozen.RMS (deriv q x) 0.35)
    (hqL : mean (fun i => |deriv (deriv q) x i|) ≤ 0.225)
    (hA : ContDiffAt ℝ 2 (fun t : ℝ => angular (θ + t • η)) x)
    (hb : deriv (deriv (fun t : ℝ => poly (angular (θ + t • η)))) x ≤ -2 * a^2 + 0.04) :
    deriv (deriv (fun t : ℝ => poly (delta (θ + t • η) (q t) (v + t • u)))) x ≤
      -2 + 0.04 + 0.29 := by
  have he (t : ℝ) (ht : AntiField (q t) m) :=
    poly_delta hm (by omega) (hθ.line hη t) ht (hv.add (hu.smul t))
  rw [bend_eq (A := fun t : ℝ => angular (θ + t • η)) (v := v) (u := u)
    (D := fun t : ℝ => delta (θ + t • η) (q t) (v + t • u))
    (hqa.mono he) hA hq, hu.transverse_value hm, hW]
  linarith only [hb, bend_bound hm hn hq₀ hq₁ hqL, hunit]

end Erdos1045.Tail
