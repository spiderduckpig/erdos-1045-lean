module

public import Diameter.GraphSlice
public import Diameter.GraphQDirectBudget

/-!
# Independent interval checks for consecutive groups of weighted chords

The exact rows, extra terms and pivots are the ones in the checked plan.
The integer estimates attached to a group are verified against all of its
real coefficients before the group is used.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Frame

variable {n d k : ℕ} (f : Frame d k) (l : QPlan k)

def qItem (u : QRow k) : PForm d k :=
  PForm.scale (Box.exactRat (u.w / (l.den:ℚ))) (f.qDirectRow l.c u)

def qExtra (u : Bonus k) : PForm d k :=
  PForm.scale (Box.exactRat (u.w / (l.den:ℚ))) (f.directBonusForm u)

def qPivot (u : Pivot) : PForm d k :=
  PForm.scale (Box.exactRat (u.w / (l.den:ℚ))) (f.packedPivotForm l.c u.j u.a)

theorem qCover {x y z : Slice.Spec}
    (ha : Slice.Covers (Slice.total (f.qItem l) l.R) x)
    (hb : Slice.Covers (Slice.total (f.qExtra l) l.A) y)
    (hc : Slice.Covers (Slice.total (f.qPivot l) l.C) z) :
    Slice.Covers (f.qDirectBudget l) (x+y+z) :=
  (ha.add hb).add hc

theorem qExclude_slice [NeZero n] {z : Fin n → ℂ}
    (p : Chart z) (hc : List.ofFn p.c = l.c) (hi : Function.Injective z)
    (hf : f.Fits p.t n) (ht : (f.t 0).x = 0) (hn : (f.t n).x = Real.pi)
    (h : f.qVerified l = true) {μ : ℚ} {τ : Type*} [Fintype τ]
    {Z : Option (Fin d) → τ → ℤ} {b t : ℕ} {spec : Slice.Spec}
    (hs : Slice.Covers (f.qDirectBudget l) spec)
    (hm : hs.form.losing_lower (boxLevel n μ) Z b t = true) :
    F p.slotsFn < level n μ := by
  have hv : f.Supports p l.c := ⟨hc,hf,by
    simp only [qVerified,Bool.and_eq_true] at h
    exact h.1.1.1,ht,hn⟩
  rw [← boxLevel_x]
  have hu := f.qMajor l p hc hi hf ht hn h
  rw [eval,← f.qDirectBudget_real l,← hs.form_real] at hu
  exact hu.trans_lt (BForm.losing_lower_sound hm _ _ (Span.remainder_nonneg _ _ hv.valid))

end Erdos1045.Sine.Frame
