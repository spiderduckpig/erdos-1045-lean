module

public import Diameter.Defs
public import Diameter.TailDelta
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Diameter.BuildAfterTailGauge

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate Topology

namespace Erdos1045.Tail

variable {n : ℕ} [NeZero n]

structure CurveBounds (D : ℝ → Pair n → ℂ) (x : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 D x
  peak : ∀ i, ‖D x i‖ ≤ 0.104
  size : Frozen.sizeSq (D x) ≤ 1.4 ^ 2
  speed : Frozen.sizeSq (deriv D x) ≤ 1.52 + 2 * 1.234 * 0.708 * 0.35 + 0.35 ^ 2 / 2
  accel : Frozen.sizeSq (deriv (deriv D) x) ≤ (0.1 + 0.708 * 1.10) ^ 2
  bend : deriv (deriv (fun t => poly (D t))) x ≤ -2 + 0.04 + 0.29

end Erdos1045.Tail
