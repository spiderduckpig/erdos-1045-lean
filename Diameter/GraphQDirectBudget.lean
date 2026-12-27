module

public import Diameter.GraphQVector
public import Diameter.SaturationPackDirect

/-!
# Sparse packed lower triangular test for plans with smooth terms
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Frame

variable {d k n : ℕ} (f : Frame d k) (l : QPlan k)

def qDirectRow (c : List ℕ) (u : QRow k) : PForm d k :=
  match u.shift with
  | none => f.directRowForm u.row
  | some r => f.smoothVec c u.i u.j r

@[simp] theorem qDirectRow_source (c : List ℕ) (u : QRow k) :
    (f.qDirectRow c u).source = f.qRowForm c u := by
  unfold qDirectRow qRowForm
  cases u.shift <;> simp

def qDirectBound (c : List ℕ) (R : List (QRow k)) (den : ℕ) : PForm d k :=
  PForm.total fun i : Fin R.length =>
    PForm.scale (Box.exactRat ((R.get i).w / (den:ℚ))) (f.qDirectRow c (R.get i))

def qDirectBudget : PForm d k :=
  f.qDirectBound l.c l.R l.den + f.directAdded l.A l.den + f.packedPivotCost l.base

theorem qDirectBudget_real : (f.qDirectBudget l).asForm.real = (f.qBudget l).real := by
  simp only [qDirectBudget,qBudget,qDirectBound,qBound,PForm.asForm_real,
    PForm.source_add,PForm.source_total,PForm.source_scale,qDirectRow_source,
    directAdded_source,packedPivotCost_source]

theorem qExclude_direct [NeZero n] {z : Fin n → ℂ}
    (p : Chart z) (hc : List.ofFn p.c = l.c) (hi : Function.Injective z)
    (hf : f.Fits p.t n) (ht : (f.t 0).x = 0) (hn : (f.t n).x = Real.pi)
    (h : f.qVerified l = true) {μ : ℚ} {τ : Type*} [Fintype τ]
    {Z : Option (Fin d) → τ → ℤ} {b t : ℕ}
    (hm : (f.qDirectBudget l).asForm.losing_lower (boxLevel n μ) Z b t = true) :
    F p.slotsFn < level n μ := by
  have hv : f.Supports p l.c := ⟨hc,hf,by
    simp only [qVerified,Bool.and_eq_true] at h
    exact h.1.1.1,ht,hn⟩
  rw [← boxLevel_x]
  have hu := f.qMajor l p hc hi hf ht hn h
  rw [eval,← f.qDirectBudget_real l] at hu
  exact hu.trans_lt (BForm.losing_lower_sound hm _ _ (Span.remainder_nonneg _ _ hv.valid))

end Erdos1045.Sine.Frame
