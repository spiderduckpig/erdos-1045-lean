module

public import Diameter.FourierAngle
public import Diameter.TailDelta
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Velocity and acceleration along an angular line

The two derivatives are computed on the vertex list and sent to chord
ratios by a fixed linear map.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Tail (angular ratios ratiosL grid)

variable {n : ℕ} [NeZero n]

def velocity (θ η : ZMod n → ℝ) (i : ZMod n) : ℂ :=
  tangent η i * Complex.exp ((θ i : ℂ) * Complex.I)

def accel (θ η : ZMod n → ℝ) (i : ZMod n) : ℂ :=
  velocity θ η i * η i * Complex.I

theorem angular_C2 (θ η : Fin n → ℝ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ angular (θ + t • η)) := by
  have h : ContDiff ℝ 2 (fun t : ℝ ↦ angleField (grid (θ + t • η))) := by
    apply contDiff_pi.mpr
    intro i
    let j := (ZMod.finEquiv n).symm i
    have hx : ContDiff ℝ 2 (fun x : ℝ ↦ ((θ j + x * η j : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ 2 (fun x : ℝ ↦ θ j + x * η j) by fun_prop)
    exact (contDiff_const.mul (hx.mul contDiff_const).cexp).sub contDiff_const
  exact (ratiosL n).contDiff.comp h

private theorem spin_deriv (θ η : Fin n → ℝ) (x : ℝ) (i : ZMod n) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (((grid (θ + t • η) i : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((grid (θ + x • η) i : ℝ) : ℂ) * Complex.I) *
        (((grid η i : ℝ) : ℂ) * Complex.I)) x := by
  let j := (ZMod.finEquiv n).symm i
  have h : HasDerivAt (fun t : ℝ ↦ θ j + t * η j) (η j) x := by
    simpa only [one_mul] using ((hasDerivAt_id' x).mul_const (η j)).const_add (θ j)
  exact (h.ofReal_comp.mul_const Complex.I).cexp

theorem angular_velocity (θ η : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ angular (θ + t • η))
      (ratios (velocity (grid (θ + x • η)) (grid η))) x := by
  have h : HasDerivAt (fun t : ℝ ↦ angleField (grid (θ + t • η)))
      (velocity (grid (θ + x • η)) (grid η)) x := by
    apply hasDerivAt_pi.mpr
    intro i
    refine (((spin_deriv θ η x i).const_mul (w i)).sub_const (w i)).congr_deriv ?_
    unfold velocity tangent
    ring
  exact (ratiosL n).hasFDerivAt.comp_hasDerivAt x h

theorem angular_accel (θ η : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ratios (velocity (grid (θ + t • η)) (grid η)))
      (ratios (accel (grid (θ + x • η)) (grid η))) x := by
  have h : HasDerivAt (fun t : ℝ ↦ velocity (grid (θ + t • η)) (grid η))
      (accel (grid (θ + x • η)) (grid η)) x := by
    apply hasDerivAt_pi.mpr
    intro i
    refine ((spin_deriv θ η x i).const_mul (tangent (grid η) i)).congr_deriv ?_
    unfold accel velocity
    ring
  exact (ratiosL n).hasFDerivAt.comp_hasDerivAt x h

theorem deriv_angular (θ η : Fin n → ℝ) :
    deriv (fun t : ℝ ↦ angular (θ + t • η)) =
      (fun t : ℝ ↦ ratios (velocity (grid (θ + t • η)) (grid η))) :=
  funext fun x ↦ (angular_velocity θ η x).deriv

theorem deriv_angular₂ (θ η : Fin n → ℝ) (x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ angular (θ + t • η))) x =
      ratios (accel (grid (θ + x • η)) (grid η)) := by
  rw [deriv_angular]
  exact (angular_accel θ η x).deriv

end Erdos1045.Spectral
