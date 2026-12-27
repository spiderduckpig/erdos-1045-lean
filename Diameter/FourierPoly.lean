module

public import Diameter.FourierSpeeds
public import Diameter.FourierPairEstimates
import Diameter.BuildGroup0358

/-!
# Differentiating the quadratic Taylor polynomial
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Tail (Pair poly angular grid ratios)
open Frozen (deriv_re)
open Finset

variable {n : ℕ} [NeZero n]

def polySlope (A V : Pair n → ℂ) : ℝ :=
  ∑ i, (2 * (V i).re - (V i * A i + A i * V i).re)

def polyBend (A V B : Pair n → ℂ) : ℝ :=
  2 * (∑ i, (B i).re) - 2 * (∑ i, (V i ^ 2).re) - 2 * (∑ i, (A i * B i).re)

theorem polySlope_deriv {A : ℝ → Pair n → ℂ} {V : Pair n → ℂ} {x : ℝ}
    (ha : HasDerivAt A V x) :
    HasDerivAt (fun t ↦ poly (A t)) (polySlope (A x) V) x := by
  unfold poly polySlope
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hi := hasDerivAt_pi.mp ha i
  simp only [sq]
  exact ((deriv_re hi).const_mul 2).sub (deriv_re (hi.mul hi))

theorem polyBend_deriv {A V : ℝ → Pair n → ℂ} {B : Pair n → ℂ} {x : ℝ}
    (ha : HasDerivAt A (V x) x) (hv : HasDerivAt V B x) :
    HasDerivAt (fun t ↦ polySlope (A t) (V t)) (polyBend (A x) (V x) B) x := by
  unfold polySlope polyBend
  simp only [Finset.mul_sum, ← sum_sub_distrib]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hi := hasDerivAt_pi.mp ha i
  have hj := hasDerivAt_pi.mp hv i
  refine (((deriv_re hj).const_mul 2).sub
    (deriv_re ((hj.mul hi).add (hi.mul hj)))).congr_deriv ?_
  simp only [sq, Complex.add_re, Complex.mul_re]
  ring

theorem angular_poly (θ η : Fin n → ℝ) (x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ poly (angular (θ + t • η)))) x =
      polyBend (angular (θ + x • η)) (ratios (velocity (grid (θ+x•η)) (grid η)))
        (ratios (accel (grid (θ+x•η)) (grid η))) := by
  have hd : deriv (fun t : ℝ ↦ poly (angular (θ + t • η))) =
      fun t : ℝ ↦ polySlope (angular (θ + t • η))
        (ratios (velocity (grid (θ+t•η)) (grid η))) :=
    funext fun t ↦ (polySlope_deriv (angular_velocity θ η t)).deriv
  rw [hd]
  exact (polyBend_deriv (angular_velocity θ η x) (angular_accel θ η x)).deriv

end Erdos1045.Spectral
