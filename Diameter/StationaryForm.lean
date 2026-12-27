module

public import Diameter.SmallSpans
import Diameter.BuildAfterWordSolved

/-! # Gradient of a sine majorant at the reference configuration -/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Filter Finset Real SecantMatrix
open scoped Topology

theorem B_deriv_center {a : ℝ} (ha : a ∈ Set.Ioo 0 π) :
    HasDerivAt (B a) 0 a := by
  have h : HasDerivAt
      (fun t => rem (fun z => -log (sin z)) (fun z => -(cos z / sin z)) a t) 0 a := by
    exact (((logSinLaw.first a ha).sub_const (-log (sin a))).sub
      (((hasDerivAt_id' a).sub_const a).const_mul (-(cos a / sin a)))).congr_deriv (by ring)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht
  exact (rem_sin ha ht).symm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem dot_deriv (g : ι → ℝ) {x : ℝ → ι → ℝ} {v : ι → ℝ}
    (hx : ∀ i, HasDerivAt (fun t => x t i) (v i) 0) :
    HasDerivAt (fun t => dot g (x t)) (dot g v) 0 := by
  unfold dot
  exact HasDerivAt.fun_sum fun i _ => (hx i).const_mul (g i)

theorem quad_deriv_center (A : ι → ι → ℝ) {x : ℝ → ι → ℝ} {v : ι → ℝ}
    (h0 : x 0 = 0) (hx : ∀ i, HasDerivAt (fun t => x t i) (v i) 0) :
    HasDerivAt (fun t => quad A (x t)) 0 0 := by
  have h : HasDerivAt (fun t => quad A (x t)) (∑ _i : ι, ∑ _j : ι, (0:ℝ)) 0 := by
    unfold quad
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact (((hx i).const_mul (A i j)).mul (hx j)).congr_deriv (by simp [h0])
  simpa only [sum_const_zero] using h

omit [Fintype κ] in
theorem Span.remainder_deriv (A : κ → Span ι) (j : κ) (h : (A j).a ∈ Set.Ioo 0 π)
    {x : ℝ → ι → ℝ} {v : ι → ℝ} (h0 : x 0 = 0)
    (hx : ∀ i, HasDerivAt (fun t => x t i) (v i) 0) :
    HasDerivAt (fun t => Span.remainder A (x t) j) 0 0 := by
  have hd := dot_deriv (A j).v hx
  have ht := hd.const_add (A j).a
  have hb : HasDerivAt (fun t => B (A j).a ((A j).atX (x t))) 0 0 := by
    have hz : (A j).atX (x 0) = (A j).a := by simp [Span.atX, dot, h0]
    have h' : HasDerivAt (B (A j).a) 0 ((A j).atX (x 0)) := by rw [hz]; exact B_deriv_center h
    have hd' : HasDerivAt (fun t => (A j).atX (x t)) (dot (A j).v v) 0 := ht
    have hprod := h'.comp 0 hd'
    rw [zero_mul] at hprod
    exact hprod
  exact (hb.sub ((hd.pow 2).const_mul (L (A j).a (A j).b))).congr_deriv (by simp [dot,h0])

theorem Form.grad {d k : ℕ} (A : Fin k → Span (Fin d))
    (h : ∀ i, (A i).a ∈ Set.Ioo 0 π) (B : Form (Fin d) (Fin k))
    (x : ℝ → Fin d → ℝ) (v : Fin d → ℝ) (h0 : x 0 = 0)
    (hx : ∀ i, HasDerivAt (fun t => x t i) (v i) 0) :
    HasDerivAt (fun t => Form.val (x t) (Span.remainder A (x t)) B) (dot B.g v) 0 := by
  have hu := dot_deriv (x := fun t => Span.remainder A (x t)) (v := 0) B.r
    (fun j => Span.remainder_deriv A j (h j) h0 hx)
  exact ((((dot_deriv B.g hx).const_add B.c).add (quad_deriv_center B.m h0 hx)).add hu).congr_deriv
    (by simp [dot])

end Erdos1045.Sine
