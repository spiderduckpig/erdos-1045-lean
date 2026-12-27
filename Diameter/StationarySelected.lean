module

public import Diameter.StationaryAngles
public import Diameter.StationaryTight
public import Diameter.SecantComparison
public import Diameter.SecantLift
public import Diameter.IntervalWitness
import Diameter.BuildAfterStationaryFermat

/-! # Stationary selection and its value in a fixed gauge -/

@[expose] public section

noncomputable section

open Metric

namespace Erdos1045.Stationary

open Secant

/-- The local equations, isolation box and geometric tests selecting one ordered reference.
The two-sided bound is for the log of the product divided by the regular value. -/
structure Selected (m : ℕ) [NeZero m] where
  center : Grid.Input (2*m)
  root : State (2*m)
  tight : root ∈ closedBall (Grid.decode center) Grid.tightRadius
  stationary : kkt (Word.endpoints (Word.canonical m)) (regular (2*m)) root = 0
  unique : ∀ y ∈ closedBall (Grid.decode center) radius,
    kkt (Word.endpoints (Word.canonical m)) (regular (2*m)) y = 0 → y = root
  nonsingular : Function.Bijective
    (jac (Word.endpoints (Word.canonical m)) (regular (2*m)) root).mulVec
  unique_multipliers : ∀ y, kkt (Word.endpoints (Word.canonical m)) (regular (2*m)) y = 0 →
    points y = points root → y = root
  canonical : Word.Canonical (m := m) (points root)
  positive : ∀ k, 0 < weights root k
  rotations : Rotations (Word.canonical m) grid mid (points root) 0.02 0.02
  energy_le : energy gridWeight (tangent (m := m) grid (points root)) ≤ 2 * 0.10^2
  log_bounds : (GridTrial.target (2*m) : ℝ) < Real.log (Δ (points root) / ((2*m:ℕ) : ℝ)^(2*m)) ∧
    Real.log (Δ (points root) / ((2*m:ℕ) : ℝ)^(2*m)) < (GridTrial.target (2*m) : ℝ) + 1/10^20

namespace Selected

variable {m : ℕ} [NeZero m] (r : Selected m)

def value : ℝ := Δ (points r.root)

theorem feasible : Feasible (points r.root) := r.canonical.1

theorem injective : Function.Injective (points r.root) := r.canonical.2.1

theorem value_pos : 0 < r.value := Δ_pos_iff.mpr r.injective

theorem value_le : r.value ≤ M (2*m) := Δ_le_M r.feasible

theorem target_lt : (GridTrial.target (2*m) : ℝ) + ((2*m:ℕ):ℝ) * Real.log ((2*m:ℕ):ℝ) <
    Real.log r.value := by
  have hp : 0 < ((2*m:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) (NeZero.pos m))
  have hx : (GridTrial.target (2*m) : ℝ) < Real.log (r.value / ((2*m:ℕ) : ℝ)^(2*m)) :=
    r.log_bounds.1
  rw [Real.log_div r.value_pos.ne' (pow_ne_zero _ hp.ne'), Real.log_pow] at hx
  exact lt_sub_iff_add_lt.mp hx

theorem exp_lt {t : ℝ}
    (h : t ≤ (GridTrial.target (2*m) : ℝ) + ((2*m:ℕ):ℝ) * Real.log ((2*m:ℕ):ℝ)) :
    Real.exp t < Δ (points r.root) :=
  (Real.lt_log_iff_exp_lt r.value_pos).mp (h.trans_lt r.target_lt)

/-- Completing the secant comparison now requires only the pair tests, matrix sign
and bounds on the two scalar comparison parameters. -/
theorem winner {L K B U : PairArray (2*m)} {τ δ : ℝ}
    (hp : PairTests grid (points r.root) B U L K)
    (ht : 0.02 ≤ τ) (hc : τ + δ + 2 * 0.02 < Real.pi)
    (hn : SecantMatrix.NegDef (winningMatrix (Word.canonical m) r.root L K τ δ 0.02 0.10)) :
    Winner (Word.canonical m) r.root L K B U τ δ 0.02 0.10 := by
  refine ⟨?_, r.injective, r.feasible, hp, r.rotations, ht, hc, by norm_num, r.energy_le, hn⟩
  rw [grid_eq_regular]
  exact r.stationary

end Selected
end Erdos1045.Stationary
