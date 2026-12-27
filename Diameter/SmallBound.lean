module

public import Diameter.SmallExtra
public import Diameter.SaturationSinePivot

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Finset

structure Pivot where
  w : ℕ
  j : ℕ
  a : ℕ

structure Plan (k : ℕ) where
  c : List ℕ
  den : ℕ
  R : List (Row k)
  A : List (Bonus k)
  C : List Pivot

variable {n d k : ℕ} [NeZero n] {z : Fin n → ℂ}

namespace Frame

variable (f : Frame d k) (l : Plan k)

def pivotCost : BForm d k :=
  BForm.total fun i : Fin l.C.length =>
    let p := l.C.get i
    BForm.scale (Box.exactRat (p.w/(l.den:ℚ))) (f.pivotForm l.c p.j p.a)

def budget := f.basic l.R l.A l.den + f.pivotCost l

def verified := f.basicOK l.c l.R l.A l.den && l.C.all (fun p => decide (p.j ≤ l.c.length))

theorem verified_keys {f : Frame d k} {l : Plan k} (h : f.verified l = true) :
    f.frameOK l.c = true := by
  simp only [verified,basicOK,Bool.and_eq_true] at h
  exact h.1.1.1

theorem major (p : Chart z) (hc : List.ofFn p.c = l.c) (hi : Function.Injective z)
    (hf : f.Fits p.t n) (ht : (f.t 0).x = 0) (hn : (f.t n).x = π)
    (h : f.verified l = true) :
    F p.slotsFn ≤ f.eval p.t (f.budget l) := by
  have hv : f.Supports p l.c := ⟨hc,hf,verified_keys h,ht,hn⟩
  simp only [verified,basicOK,Bool.and_eq_true] at h
  rw [budget,eval,BForm.real_add,Form.val_add]
  apply (hv.basic_upper h.1.1.2 h.1.2 hi).trans
  apply le_add_of_nonneg_right
  rw [pivotCost,BForm.real_total,Form.val_total]
  apply sum_nonneg
  intro i _
  dsimp only
  rw [BForm.real_scale,Form.val_scale,Box.rat_x]
  have hj := of_decide_eq_true (List.all_eq_true.mp h.2 _ (l.C.get_mem i))
  exact mul_nonneg (by positivity) (f.pivot_nonneg p hc hf _ _ hj _)

theorem exclude (p : Chart z) (hc : List.ofFn p.c = l.c) (hi : Function.Injective z)
    (hf : f.Fits p.t n) (ht : (f.t 0).x = 0) (hn : (f.t n).x = π)
    (h : f.verified l = true) {μ : ℚ} {τ : Type*} [Fintype τ]
    {Z : Option (Fin d) → τ → ℤ} {b : ℕ}
    (hm : (f.budget l).losing (boxLevel n μ) Z b = true) :
    F p.slotsFn < level n μ := by
  have hv : f.Supports p l.c := ⟨hc,hf,verified_keys h,ht,hn⟩
  rw [← boxLevel_x]
  exact (f.major l p hc hi hf ht hn h).trans_lt
    (BForm.losing_sound hm _ _ (Span.remainder_nonneg _ _ hv.valid))

end Frame

namespace Plan

def tight (l : Plan k) := l.R.all Row.tight &&
  l.A.all fun a => match a.op with | .transfer _ _ _ => true | _ => false

end Plan

/-- A uniform diagonal correction for closure at a stationary reference. -/
def correction (d k : ℕ) (r : ℚ) : BForm d k :=
  BForm.scale (Box.exactRat r)
    (BForm.total fun i : Fin d => BForm.sq (fun j => if i=j then 1 else 0))

theorem correction_eq (x : Fin d → ℝ) (r : ℚ) :
    SecantMatrix.quad (correction d k r).real.m x = (r:ℝ) * ∑ i, x i ^ 2 := by
  rw [correction,BForm.real_scale,BForm.real_total,Box.rat_x]
  simp only [Form.scale,Form.total,SecantMatrix.quad_scale,SecantMatrix.quad_sum,
    BForm.real_sq,Form.sq,SecantMatrix.quad_outer]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have he (j : Fin d) : (if i=j then (1:Box) else 0).x = if i=j then 1 else 0 := by
    split <;> rfl
  simp [he,pow_two]

end Erdos1045.Sine
