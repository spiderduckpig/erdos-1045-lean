module

public import Diameter.Defs
public import Diameter.BoxChartGrad

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Chart.Domain

open Real Filter Topology

variable {n t : ℝ} {D h r : ℝ → ℝ}

theorem second (hd : Domain n (D t) (h t) (r t))
    (hD : ContDiffAt ℝ 2 D t) (hh : ContDiffAt ℝ 2 h t) (hr : ContDiffAt ℝ 2 r t) :
    deriv (deriv (fun u => G (D u) (h u) (r u))) t =
      GD (D t) (h t) (r t) * deriv (deriv D) t +
      Gh (D t) (h t) (r t) * deriv (deriv h) t +
      Gr (D t) (h t) (r t) * deriv (deriv r) t +
      GDD (D t) (h t) (r t) * (deriv D t) ^ 2 +
      2 * GDh (D t) (h t) (r t) * deriv D t * deriv h t +
      2 * GDr (D t) (h t) (r t) * deriv D t * deriv r t +
      Ghh (D t) (h t) (r t) * (deriv h t) ^ 2 +
      2 * Ghr (D t) (h t) (r t) * deriv h t * deriv r t +
      Grr (D t) (h t) (r t) * (deriv r t) ^ 2 := by
  have hc : ContinuousAt (fun u => 4 - E (D u) (h u) (r u) ^ 2) t :=
    continuousAt_const.sub (((hD.continuousAt.mul hh.sin.continuousAt).add
      hr.continuousAt).pow 2)
  have he : deriv (fun u => G (D u) (h u) (r u)) =ᶠ[𝓝 t] fun u =>
      GD (D u) (h u) (r u) * deriv D u + Gh (D u) (h u) (r u) * deriv h u +
      Gr (D u) (h u) (r u) * deriv r u := by
    filter_upwards [hc.eventually (Ioi_mem_nhds hd.radicand), hD.eventually (by simp),
      hh.eventually (by simp), hr.eventually (by simp)] with u hu h₁ h₂ h₃
    exact (deriv_first hu (h₁.differentiableAt (by norm_num)).hasDerivAt
      (h₂.differentiableAt (by norm_num)).hasDerivAt
      (h₃.differentiableAt (by norm_num)).hasDerivAt).deriv
  have dD := (hD.differentiableAt (by norm_num)).hasDerivAt
  have dh := (hh.differentiableAt (by norm_num)).hasDerivAt
  have dr := (hr.differentiableAt (by norm_num)).hasDerivAt
  obtain ⟨h₁,h₂,h₃⟩ := hd.gradient dD dh dr
  have dD' := (hD.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have dh' := (hh.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have dr' := (hr.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have hsum := ((h₁.mul dD').add (h₂.mul dh')).add (h₃.mul dr')
  rw [he.deriv_eq]
  exact hsum.deriv.trans (by ring)

end Erdos1045.Box.Chart.Domain
