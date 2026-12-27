module

public import Diameter.FiltersScale
import Diameter.BuildGroup0371

@[expose] public section

noncomputable section

namespace Erdos1045.Filters.Band

variable {n : ℕ} {G τ δ b R : ℝ} {q : Band ℝ}

theorem Priced.eliminate (h : q.Priced n G τ δ b R) {y z r j μ p : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hr : 0 ≤ r) (hj : 0 ≤ j)
    (h₁ : r ≤ (q.o+1.006*δ*n*1.031/6.27)*y+q.e*j)
    (h₂ : j ≤ n*q.hi + r + q.v*z + q.t*q.o*y)
    (hp : p ≤ q.s*y + q.g*((q.o^2+0.011*1.031^2)/6.27*y^2 +
      1.003*1.031/n*y*j + 1.003*6.284/4/(n:ℝ)^2*j^2))
    (hμ : μ ≤ p + q.F^2/2 + q.twice*((1+q.t)*y + q.x*(1.253*z+0.708*r)) -
      q.A*y^2 - q.B*z^2 + q.C*r^2) :
    μ < q.target := by
  have hr' : r ≤ q.alpha*y+q.beta*z+q.eta := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h.e₁)
    have he := h.e₀
    linear_combination h₁ + q.e * h₂ + y * h.ys + z * h.zs + h.cs
  have hj' : j ≤ (q.alpha+q.t*q.o)*y+(q.beta+q.v)*z+(q.eta+n*q.hi) := by
    linarith only [hr',h₂]
  have hc : 0 ≤ q.C := by linarith only [h.odd.nonneg,h.odd.first]
  have ht := h.co₀
  have hx := h.disk.positive
  have hg := h.g₀
  refine lt_of_le_of_lt ?_ (h.pass.bound hc (show 0 ≤ q.twice*q.x*0.708 by positivity)
    (show 0 ≤ q.g*(1.003*1.031/n) by positivity)
    (show 0 ≤ q.g*(1.003*6.284/4/(n:ℝ)^2) by positivity)
    hy hr hj hr' hj')
  unfold Form.eval form
  dsimp only
  linear_combination hp + hμ

end Erdos1045.Filters.Band
