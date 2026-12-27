module

public import Diameter.Defs
public import Diameter.TailCurve
public import Diameter.TailCurveUnit
public import Diameter.FourierCurve
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Diameter.BuildAfterStationaryDet

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate Topology

namespace Erdos1045.Tail

theorem curve_final {m : ℕ} [NeZero m] (hn : 128 ≤ 2*m) (θ η : Fin (2*m) → ℝ)
    (q : ℝ → Fin (2*m) → ℝ) (v u : ZMod (2*m) → ℂ) (x : ℝ)
    (hθ : ∀ i, θ (i + Word.half m) = θ i) (hη : ∀ i, η (i + Word.half m) = η i)
    (hmθ : mean θ = 0) (hmη : mean η = 0) (hv : Free v m) (hu : Free u m)
    (hs : Frozen.aS (θ + x • η) ≤ 8 / ((2*m : ℕ) : ℝ))
    (hw : √(V (edgeReal (v + x • u))) ≤ 5 / ((2*m : ℕ) : ℝ))
    (hunit : Frozen.aS η ^ 2 + (√(V (edgeReal u))) ^ 2 = 1)
    (hq : ContDiffAt ℝ 2 q x) (hqa : ∀ᶠ t in 𝓝 x, AntiField (q t) m)
    (hq₀ : ∀ i, |q x i| ≤ 1.8)
    (hq₁ : Frozen.RMS (deriv q x) 0.35)
    (hq₂ : Frozen.RMS (deriv (deriv q) x) 1.10)
    (hqL : mean (fun i => |deriv (deriv q) x i|) ≤ 0.225) :
    CurveBounds (fun t => delta (θ + t • η) (q t) (v + t • u)) x := by
  have hθ' := half_word_iff.mpr hθ
  have hη' := half_word_iff.mpr hη
  exact curve_bounds rfl hn θ η q v u x (Frozen.aS η) (√(V (edgeReal u))) hθ' hη' hv hu hw
    (Real.sq_sqrt (V_nonneg _)).symm hunit hq hqa hq₀ hq₁ hq₂ hqL
    (angular_C2 θ η) (angular_curve_of_half rfl hn θ η x hθ' hη'
      (sum_zero_mean hmθ) (sum_zero_mean hmη) hs (unit_bounds hunit).1)

end Erdos1045.Tail
