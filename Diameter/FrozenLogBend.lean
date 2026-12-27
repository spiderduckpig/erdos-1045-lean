module

public import Diameter.Defs
public import Diameter.FrozenLogCost
public import Diameter.TailCurveDefs

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real Finset Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {D : ℝ → ι → ℂ} {x : ℝ}

def logObjective (d : ι → ℂ) : ℝ := ∑ i, 2 * log ‖1 + d i‖
def quadObjective (d : ι → ℂ) : ℝ := ∑ i, (2 * (d i).re - (d i ^ 2).re)

theorem log_bend (h : ContDiffAt ℝ 2 D x) (hn : ∀ i, 1 + D x i ≠ 0) :
    HasDerivAt (deriv (fun t => logObjective (D t)))
      (∑ i, logAccel (D x i) (deriv D x i) (deriv (deriv D) x i)) x := by
  have h₁ := hasDerivAt_pi.mp (h.differentiableAt (by decide)).hasDerivAt
  have h' : ContDiffAt ℝ 1 (deriv D) x := h.derivWithin (by norm_num)
  have h₂ := hasDerivAt_pi.mp (h'.differentiableAt (by decide)).hasDerivAt
  have hg : HasDerivAt (fun t => ∑ i, logSpeed (D t i) (deriv D t i))
      (∑ i, logAccel (D x i) (deriv D x i) (deriv (deriv D) x i)) x := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (deriv_re ((h₂ i).div ((h₁ i).const_add 1) (hn i))).const_mul 2
  have hm : ∀ᶠ t in 𝓝 x, ∀ i, 1 + D t i ≠ 0 :=
    eventually_all.mpr fun i => ((h₁ i).const_add 1).continuousAt.eventually_ne (hn i)
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [h.eventually (by decide), hm] with t ht hn'
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro i _
  exact deriv_log_norm ((hasDerivAt_pi.mp (ht.differentiableAt (by decide)).hasDerivAt i).const_add 1)
    (hn' i)

theorem quad_bend (h : ContDiffAt ℝ 2 D x) :
    HasDerivAt (deriv (fun t => quadObjective (D t)))
      (∑ i, polyAccel (D x i) (deriv D x i) (deriv (deriv D) x i)) x := by
  have h₁ := hasDerivAt_pi.mp (h.differentiableAt (by decide)).hasDerivAt
  have h' : ContDiffAt ℝ 1 (deriv D) x := h.derivWithin (by norm_num)
  have h₂ := hasDerivAt_pi.mp (h'.differentiableAt (by decide)).hasDerivAt
  have hg : HasDerivAt (fun t => ∑ i, polySpeed (D t i) (deriv D t i))
      (∑ i, polyAccel (D x i) (deriv D x i) (deriv (deriv D) x i)) x := by
    apply HasDerivAt.fun_sum
    intro i _
    exact ((deriv_re (h₂ i)).const_mul 2).sub
      (deriv_re (((h₂ i).mul (h₁ i)).add ((h₁ i).mul (h₂ i))))
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [h.eventually (by decide)] with t ht
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro i _
  have hh := hasDerivAt_pi.mp (ht.differentiableAt (by decide)).hasDerivAt i
  simp only [sq]
  exact ((deriv_re hh).const_mul 2).sub (deriv_re (hh.mul hh))

end Erdos1045.Frozen
