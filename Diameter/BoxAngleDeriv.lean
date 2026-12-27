module

public import Diameter.Defs
public import Diameter.EvenContactDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Diameter.BuildAfterStationaryDeformScore

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Chart

open Real Frozen Tail EvenContact

variable {n : ℕ} [NeZero n] (θ₀ η : Fin n → ℝ) (x : ℝ) (i : Fin n)

def D₁ : ℝ := deriv (fun t : ℝ => D (θ₀ + t • η) i) x
def D₂ : ℝ := deriv (deriv (fun t : ℝ => D (θ₀ + t • η) i)) x
def h₁ : ℝ := deriv (fun t : ℝ => h (θ₀ + t • η) i) x
def h₂ : ℝ := deriv (deriv (fun t : ℝ => h (θ₀ + t • η) i)) x

theorem D_smooth : ContDiff ℝ 2 (fun t : ℝ => D (θ₀ + t • η) i) := by
  simp only [D, applied, omegaField, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

theorem h_smooth : ContDiff ℝ 2 (fun t : ℝ => h (θ₀ + t • η) i) := by
  simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

theorem affine_applied (t : ℝ) :
    applied n (omegaField (θ₀ + t • η) i) =
      applied n (omegaField θ₀ i) + t * (omegaField η i / n) := by
  simp only [applied, omegaField, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem applied_deriv :
    HasDerivAt (fun t : ℝ => applied n (omegaField (θ₀ + t • η) i)) (omegaField η i / n) x := by
  simp only [affine_applied θ₀ η i]
  simpa only [one_mul] using
    (((hasDerivAt_id' x).mul_const (omegaField η i / n)).const_add (applied n (omegaField θ₀ i)))

theorem D₁_eq :
    D₁ θ₀ η x i = -(2 * sin (applied n (omegaField (θ₀ + x • η) i))) *
      (omegaField η i / n) := by
  unfold D₁
  exact ((applied_deriv θ₀ η x i).cos.const_mul 2).deriv.trans (by ring)

theorem D₂_eq :
    D₂ θ₀ η x i = -(2 * cos (applied n (omegaField (θ₀ + x • η) i))) *
      (omegaField η i / n) ^ 2 := by
  change deriv (fun t => D₁ θ₀ η t i) x = _
  simp only [D₁_eq]
  exact (((applied_deriv θ₀ η x i).sin.const_mul 2).neg.mul_const
    (omegaField η i / n)).deriv.trans (by ring)

theorem affine_h (t : ℝ) : h (θ₀ + t • η) i = h θ₀ i + t * h η i := by
  simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem h₁_eq : h₁ θ₀ η x i = h η i := by
  unfold h₁
  simp only [affine_h θ₀ η i]
  simpa only [one_mul] using (((hasDerivAt_id' x).mul_const (h η i)).const_add (h θ₀ i)).deriv

theorem h₂_zero : h₂ θ₀ η x i = 0 := by
  change deriv (fun t => h₁ θ₀ η t i) x = _
  simp only [h₁_eq]
  exact (hasDerivAt_const x _).deriv

end Erdos1045.Box.Chart
