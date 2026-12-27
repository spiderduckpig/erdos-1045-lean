module

public import Diameter.GraphSlice
public import Diameter.SaturationPackDirect

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Frame

variable {d k n : ℕ} [NeZero n] {z : Fin n → ℂ} {τ : Type*} [Fintype τ]
variable (f : Frame d k) (l : Plan k)

def arcSlice (u : Row k) :=
  PForm.scale (Box.exactRat (u.w / (l.den:ℚ))) (f.directRowForm u)

def bonusSlice (u : Bonus k) :=
  PForm.scale (Box.exactRat (u.w / (l.den:ℚ))) (f.directBonusForm u)

def pivotSlice (u : Pivot) :=
  PForm.scale (Box.exactRat (u.w / (l.den:ℚ))) (f.packedPivotForm l.c u.j u.a)

theorem directCover {x y z : Slice.Spec}
    (ha : Slice.Covers (Slice.total (f.arcSlice l) l.R) x)
    (hb : Slice.Covers (Slice.total (f.bonusSlice l) l.A) y)
    (hc : Slice.Covers (Slice.total (f.pivotSlice l) l.C) z) :
    Slice.Covers (f.directBudget l) (x+y+z) :=
  (ha.add hb).add hc

theorem exclude_slice (p : Chart z) (hc : List.ofFn p.c = l.c) (hi : Function.Injective z)
    (hf : f.Fits p.t n) (ht : (f.t 0).x = 0) (hn : (f.t n).x = Real.pi)
    (h : f.verified l = true) {μ : ℚ} {Z : Option (Fin d) → τ → ℤ} {b t : ℕ}
    {u : Slice.Spec} (hs : Slice.Covers (f.directBudget l) u)
    (hm : hs.form.losing_lower (boxLevel n μ) Z b t = true) :
    F p.slotsFn < level n μ := by
  have hv : f.Supports p l.c := ⟨hc,hf,verified_keys h,ht,hn⟩
  rw [← boxLevel_x]
  have hu := f.major l p hc hi hf ht hn h
  rw [eval,← f.direct_real,← hs.form_real] at hu
  exact hu.trans_lt (BForm.losing_lower_sound hm _ _ (Span.remainder_nonneg _ _ hv.valid))

end Erdos1045.Sine.Frame
