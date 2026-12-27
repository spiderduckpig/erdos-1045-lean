module

public import Diameter.Defs
public import Diameter.TailLine
public import Diameter.FrozenAngle
import Diameter.BuildAfterFrozenHessian

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n : ℕ} [NeZero n] {η : Fin n → ℝ} {u : ZMod n → ℂ}

theorem unit_bounds (hunit : Frozen.aS η ^ 2 + (√(V (edgeReal u))) ^ 2 = 1) :
    Frozen.aS η ≤ 1 ∧ V (edgeReal u) ≤ 1 := by
  have hv := V_nonneg (edgeReal u)
  rw [Real.sq_sqrt hv] at hunit
  constructor
  · nlinarith only [hv, hunit]
  · linarith only [hunit, sq_nonneg (Frozen.aS η)]

theorem sum_zero_mean (h : mean η = 0) : ∑ i, η i = 0 :=
  (mul_eq_zero.mp h).resolve_left (inv_ne_zero (NeZero.ne (n : ℝ)))

end Erdos1045.Tail
