module

public import Diameter.StationaryCorner
public import Diameter.GraphSlotValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # First-order perturbations of the two free corners -/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Filter Finset
open scoped Topology

theorem hasDerivAt_ray {f : ℝ → ℝ} {v : ℝ} (h : HasDerivAt f v 0) :
    HasDerivAt (fun s => ray (f s)) (ray (f 0) * ((v : ℂ) * Complex.I)) 0 :=
  (h.ofReal_comp.mul_const Complex.I).cexp

theorem hasDerivAt_vertexValue {u : ℝ → ℕ → ℝ} {x : ℕ → ℝ}
    (h : ∀ k, HasDerivAt (fun s => u s k) (x k) 0) (c : List ℕ) (j : ℕ) :
    HasDerivAt (fun s => vertexValue c (u s) j)
      ((∑ k ∈ range j, (-1:ℂ)^k * ray (u 0 ((c.take k).sum)) * (x ((c.take k).sum) : ℂ)) *
        Complex.I) 0 := by
  rw [Finset.sum_mul]
  unfold vertexValue
  refine HasDerivAt.fun_sum fun k _ => ?_
  simp only [mul_assoc]
  exact (hasDerivAt_ray (h ((c.take k).sum))).const_mul _

namespace Corner

/-- Replacing a path by another with the same first derivative preserves
the derivative of any differentiable scalar observable. -/
theorem transport {g f : ℝ → ℂ} {r : ℂ → ℝ} {x : ℂ} {v : ℝ}
    (hr : DifferentiableAt ℝ r (f 0)) (hf : HasDerivAt f x 0)
    (hg : HasDerivAt g x 0) (he : g 0 = f 0)
    (hd : HasDerivAt (fun s => r (f s)) v 0) :
    HasDerivAt (fun s => r (g s)) v 0 := by
  have d := hr.hasFDerivAt
  have hn := d.comp_hasDerivAt 0 hf
  have ht := d.comp_hasDerivAt_of_eq 0 hg he.symm
  exact ht.congr_deriv (hn.unique hd)

variable {f g : ℝ → ℝ} {x y : ℝ} {e : ℝ → ℂ}

theorem correct (ha : 0 < f 0) (hab : f 0 < g 0) (hb : g 0 < π)
    (hf : HasDerivAt f x 0) (hg : HasDerivAt g y 0)
    (he : e 0 = 0) (hd : HasDerivAt e 0 0) :
    let z := fun s => segment (f s) (g s) - e s
    (left (z 0) = f 0 ∧ right (z 0) = g 0) ∧
    HasDerivAt (fun s => left (z s)) x 0 ∧
    HasDerivAt (fun s => right (z s)) y 0 ∧
    ∀ᶠ s in 𝓝 (0:ℝ), segment (left (z s)) (right (z s)) = z s := by
  let p := fun s => segment (f s) (g s)
  let z := fun s => p s - e s
  have hz : z 0 = p 0 := by simp [z,he]
  have hp : HasDerivAt p _ 0 := (hasDerivAt_ray hg).sub (hasDerivAt_ray hf)
  have hdz : HasDerivAt z (ray (g 0) * ((y:ℂ) * Complex.I) - ray (f 0) * ((x:ℂ) * Complex.I)) 0 := by
    have h := hp.sub hd
    rw [sub_zero] at h
    exact h
  have hr : ∀ᶠ s in 𝓝 (0:ℝ), left (p s) = f s ∧ right (p s) = g s := by
    filter_upwards [hf.continuousAt.eventually (lt_mem_nhds ha),
      hf.continuousAt.eventually_lt hg.continuousAt hab,
      hg.continuousAt.eventually (gt_mem_nhds hb)] with s hs ht hu
    exact recover hs ht hu
  obtain ⟨hl,hu⟩ := smooth ha hab hb
  have h₀ : left (z 0) = f 0 ∧ right (z 0) = g 0 := by rw [hz]; exact recover ha hab hb
  refine ⟨h₀,transport (f := p) (g := z) hl hp hdz hz
    (hf.congr_of_eventuallyEq (hr.mono fun _ h => h.1)),
    transport (f := p) (g := z) hu hp hdz hz (hg.congr_of_eventuallyEq (hr.mono fun _ h => h.2)),?_⟩
  have ht : ‖z 0‖ < 2 := by rw [hz]; exact (len ha hab hb).2
  filter_upwards [hdz.continuousAt.norm.eventually (gt_mem_nhds ht)] with s hs
  exact reconstruct hs.le

end Corner
end Erdos1045.Sine
