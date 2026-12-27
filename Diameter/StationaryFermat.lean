module

public import Diameter.StationaryDeformScore
public import Diameter.StationaryForm
public import Diameter.GraphCorners
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Diameter.BuildGroup0388

/-! # Tangent cancellation for a touching sine majorant -/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Filter Finset
open scoped Topology

variable {d k : ℕ}

theorem Form.val_origin (A : Fin k → Span (Fin d)) (h : ∀ i, (A i).a ∈ Set.Ioo 0 π)
    (B : Form (Fin d) (Fin k)) :
    Form.val 0 (Span.remainder A 0) B = B.c := by
  have hu : Span.remainder A 0 = 0 := by
    funext i
    simp [Span.remainder,Span.atX,dot,Sine.B,div_self (sin_pos_of_mem_Ioo (h i)).ne']
  rw [hu]
  simp [Form.val,dot,SecantMatrix.quad]

namespace Seed

variable {z : Fin (d+1) → ℂ} {c : List ℕ} (s : Seed z c)

def shift (t : ℕ → ℝ) (i : Fin d) : ℝ := t (i.val+1) - s.t (i.val+1)

theorem shift_self : s.shift s.t = 0 := by funext i; simp [shift]

/-- A local upper bound exact at a stationary seed has no first-order
component along the kernel of the linearized closure equation. -/
theorem tangent_grad (hlen : 3 ≤ c.length) (hsum : c.sum = d+1)
    (hpos : ∀ i ∈ c, 0 < i) (hi : Function.Injective z)
    (hc : ∀ i j, ‖s.slotsFn i - s.slotsFn j‖ = 1 ↔ Contact c i.val j.val = true)
    (hstat : ∀ v : Fin (d+1) → ℂ, (∀ i j, ‖s.slotsFn i - s.slotsFn j‖ = 1 →
      ((v i - v j) / (s.slotsFn i - s.slotsFn j)).re = 0) →
      (∑ i, ∑ j ∈ Iio i, ((v i - v j) / (s.slotsFn i - s.slotsFn j)).re) = 0)
    (A : Fin k → Span (Fin d)) (h : ∀ i, (A i).a ∈ Set.Ioo 0 π)
    (B : Form (Fin d) (Fin k)) (he : B.c = F s.slotsFn)
    (hu : ∀ᶠ t in 𝓝 s.t, t 0 = 0 → t (d+1) = π →
      (∑ j ∈ range c.length, (-1:ℂ)^j * ray (t ((c.take j).sum))) = 0 →
      F (fun i : Fin (d+1) => slotValue c t i.val) ≤
        Form.val (s.shift t) (Span.remainder A (s.shift t)) B)
    (y : Fin d → ℝ) (hy : ∑ l, cornerVector c s.t l * (y l : ℂ) = 0) : dot B.g y = 0 := by
  obtain ⟨u,h₀,hd,hu₀⟩ := s.deform hlen hsum hpos (extend y) (by simp [extend])
    (by simp [extend]) ((corner_dot c s.t y).trans hy)
  let x := fun a => s.shift (u a)
  let p := fun a => F (fun i : Fin (d+1) => slotValue c (u a) i.val)
  let q := fun a => Form.val (x a) (Span.remainder A (x a)) B
  have hp : HasDerivAt p 0 0 :=
    s.F_deform hsum hpos hi hc hstat h₀ hd (hu₀.mono fun _ ha => ha.2.2.2)
  have x₀ : x 0 = 0 := by simp only [x,h₀,s.shift_self]
  have hx (i : Fin d) : HasDerivAt (fun a => x a i) (y i) 0 := by
    have hh := (hd (i.val+1)).sub_const (s.t (i.val+1))
    rw [extend_succ] at hh
    exact hh
  have hq : HasDerivAt q (dot B.g y) 0 := Form.grad A h B x y x₀ hx
  have hpq : q 0 = p 0 := by
    have hp₀ : (fun i : Fin (d+1) => slotValue c (u 0) i.val) = s.slotsFn := by
      funext i
      rw [h₀, s.slotsFn_eq_slotValue hsum]
    simp only [q,p,x₀,Form.val_origin A h,he,hp₀]
  have ht : Tendsto u (𝓝 (0:ℝ)) (𝓝 s.t) := by
    rw [← h₀]
    exact (continuousAt_pi.mpr fun i => (hd i).continuousAt : ContinuousAt u 0)
  have hmin : IsLocalMin (fun a => q a - p a) 0 := by
    change ∀ᶠ a in 𝓝 (0:ℝ), q 0 - p 0 ≤ q a - p a
    rw [hpq,sub_self]
    filter_upwards [hu₀, ht.eventually hu] with a ha hbound
    exact sub_nonneg.mpr (hbound ha.1 ha.2.1 ha.2.2.2)
  simpa only [sub_zero] using hmin.hasDerivAt_eq_zero (hq.sub hp)

end Seed
end Erdos1045.Sine
