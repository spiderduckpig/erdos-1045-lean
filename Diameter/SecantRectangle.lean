module

public import Diameter.Defs
public import Diameter.SecantRectangleInner

/-!
# Certified scalar positivity for the finite cone tests

Every comparison uses the coefficient lower endpoints and the domain
upper endpoints. The cost is increasing in all four coefficients because
the coefficient of `x` is exactly `(r*(1-z)-1)^2`.
-/

@[expose] public section

namespace Erdos1045.Secant.Rectangle

open Cone

theorem Test.cast {x i e t R H L a : ℚ} (h : Test x i e t R H L a) :
    Test (x : ℝ) i e t R H L a := by
  simp only [Test, Outer, Quadratic, weight, num, den, ge_iff_le] at h ⊢
  exact_mod_cast h

theorem pass_sound {x i e t R H : ℚ} (h : pass x i e t R H = true) :
    Scalar (x : ℝ) i e t R H := by
  have hc : Test x i e t R H (cut x i e R H) (anchor x i e t R H) := of_decide_eq_true h
  exact fun _ _ hr hu hz hh ↦ hc.cast.nonneg hr hu hz hh

theorem sound {X I E T M B : QI} {x i e t R H : ℝ}
    (hx : X.Holds x) (hi : I.Holds i) (he : E.Holds e) (ht : T.Holds t)
    (hR : M.Holds R) (hH : B.Holds H) (hc : Check X I E T M B = true) :
    Scalar x i e t R H := by
  have hp : pass X.lo I.lo E.lo T.lo M.hi B.hi = true := hc
  have hv : Test X.lo I.lo E.lo T.lo M.hi B.hi (cut X.lo I.lo E.lo M.hi B.hi)
      (anchor X.lo I.lo E.lo T.lo M.hi B.hi) := of_decide_eq_true hp
  have hu : B.hi ≤ 2 := hv.1
  intro r z hr hr' hz hz'
  exact (pass_sound hp r z hr (hr'.trans hR.2) hz (hz'.trans hH.2)).trans
    (cost_le hx.1 hi.1 he.1 ht.1 hr hz ((hz'.trans hH.2).trans (by exact_mod_cast hu)))

end Erdos1045.Secant.Rectangle
