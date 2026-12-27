module

public import Diameter.Defs
public import Diameter.TailLine
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Diameter.BuildAfterFiltersAssemble

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate Topology

namespace Erdos1045.Tail

variable {n : ℕ} [NeZero n] {x : ℝ} {A : ℝ → Pair n → ℂ} {q : ℝ → Fin n → ℝ}

def motion (A : ℝ → Pair n → ℂ) (q : ℝ → Fin n → ℝ) (v u : ZMod n → ℂ) (t : ℝ) :
    Pair n → ℂ :=
  A t + (ratios (complete n (q t)) + ratios (v + t • u))

theorem motion_smooth (hA : ContDiffAt ℝ 2 A x) (hq : ContDiffAt ℝ 2 q x)
    (v u : ZMod n → ℂ) : ContDiffAt ℝ 2 (motion A q v u) x := by
  have hC := (complete n).contDiff.contDiffAt.fun_comp x hq
  have hv : ContDiffAt ℝ 2 (fun t : ℝ => v + t • u) x :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  exact hA.add (((ratiosL n).contDiff.contDiffAt.fun_comp x hC).add
    ((ratiosL n).contDiff.contDiffAt.fun_comp x hv))

theorem motion_slope (hA : HasDerivAt A (deriv A x) x) (hq : HasDerivAt q (deriv q x) x)
    (v u : ZMod n → ℂ) :
    HasDerivAt (motion A q v u)
      (deriv A x + (ratios (complete n (deriv q x)) + ratios u)) x :=
  hA.fun_add ((linear_derivative (ratiosL n) (linear_derivative (complete n) hq)).fun_add
    (linear_derivative (ratiosL n) (line_derivative v u x)))

theorem motion_second (hA : ContDiffAt ℝ 2 A x) (hq : ContDiffAt ℝ 2 q x)
    (v u : ZMod n → ℂ) :
    deriv (deriv (motion A q v u)) x =
      deriv (deriv A) x + ratios (complete n (deriv (deriv q) x)) := by
  have he : deriv (motion A q v u) =ᶠ[𝓝 x]
      (fun y => deriv A y + (ratios (complete n (deriv q y)) + ratios u)) :=
    ((slope_near hA).and (slope_near hq)).mono fun _ hy => (motion_slope hy.1 hy.2 v u).deriv
  rw [he.deriv_eq]
  exact ((slope_slope hA).fun_add ((linear_derivative (ratiosL n)
    (linear_derivative (complete n) (slope_slope hq))).add_const (ratios u))).deriv

end Erdos1045.Tail
