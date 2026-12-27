module

public import Diameter.GraphMatrixLower
public import Diameter.GraphSmoothFrame

/-!
# Weighted chord estimates including the smooth comparison
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Finset Fin.NatCast

/-- An absent shift uses the ordinary chord estimate. A supplied shift
adds the requested multiple of the closure relation to the slot difference. -/
structure QRow (k : ℕ) where
  row : Row k
  shift : Option ℚ

structure QPlan (k : ℕ) where
  c : List ℕ
  den : ℕ
  R : List (QRow k)
  A : List (Bonus k)
  C : List Pivot

variable {n d k : ℕ} [NeZero n] {z : Fin n → ℂ} {c : List ℕ}

def QPlan.base (l : QPlan k) : Plan k := ⟨l.c,l.den,[],l.A,l.C⟩

namespace QRow

def i (u : QRow k) := u.row.i
def j (u : QRow k) := u.row.j
def w (u : QRow k) := u.row.w

end QRow

namespace Frame

variable (f : Frame d k) (l : QPlan k)

def qRowOK (c : List ℕ) (u : QRow k) : Bool :=
  match u.shift with
  | none => f.rowOK c u.row
  | some r => f.smoothOK c u.i u.j r

def qRowForm (c : List ℕ) (u : QRow k) : BForm d k :=
  match u.shift with
  | none => f.rowForm u.row
  | some r => f.smoothForm c u.i u.j r

def qRowsOK (c : List ℕ) (R : List (QRow k)) (den : ℕ) : Bool :=
  CoversTest c R QRow.i QRow.j QRow.w den && R.all (f.qRowOK c)

def qBound (c : List ℕ) (R : List (QRow k)) (den : ℕ) : BForm d k :=
  BForm.total fun i : Fin R.length =>
    BForm.scale (Box.exactRat ((R.get i).w / (den:ℚ))) (f.qRowForm c (R.get i))

def qBudget : BForm d k :=
  f.qBound l.c l.R l.den + f.added l.A l.den + f.pivotCost l.base

def qVerified : Bool :=
  f.frameOK l.c && f.qRowsOK l.c l.R l.den && l.A.all f.bonusOK &&
    l.C.all (fun p => decide (p.j ≤ l.c.length))

namespace Supports

variable {f} {p : Chart z} (h : f.Supports p c)
include h

theorem qRowUpper {u : QRow k} (hu : f.qRowOK c u = true)
    (hi : u.i < n) (hj : u.j < u.i) (hp : Function.Injective p.slotsFn) :
    log ‖p.slotsFn u.i - p.slotsFn u.j‖ ≤ f.eval p.t (f.qRowForm c u) := by
  unfold qRowForm
  unfold qRowOK at hu
  cases hm : u.shift with
  | none =>
    rw [hm] at hu
    exact h.row_upper (u := u.row) hu hi hj hp
  | some r =>
    rw [hm] at hu
    have h₁ : (u.i : Fin n).val = u.i := by simp [Fin.val_natCast,Nat.mod_eq_of_lt hi]
    have h₂ : (u.j : Fin n).val = u.j := by simp [Fin.val_natCast,Nat.mod_eq_of_lt (hj.trans hi)]
    have hn : (u.i : Fin n) ≠ (u.j : Fin n) := by
      intro he
      rw [he,h₂] at h₁
      omega
    have hd := norm_pos_iff.mpr (sub_ne_zero.mpr (hp.ne hn))
    have he := h.smooth_upper (r := r) (by rw [h₁,h₂]; exact hu) hd
    rw [h₁,h₂] at he
    exact he

theorem qRowsUpper {R : List (QRow k)} {den : ℕ} (hr : f.qRowsOK c R den = true)
    (hi : Function.Injective z) :
    F p.slotsFn ≤ f.eval p.t (f.qBound c R den) := by
  rw [qRowsOK,Bool.and_eq_true] at hr
  have hc := p.covers_sound h.word R QRow.i QRow.j QRow.w den hr.1
  have hh := hc.upper (fun i _ => by positivity)
    (f := fun i => f.eval p.t (f.qRowForm c (R.get i))) (fun i _ => by
      have hb := CoversTest.bounds hr.1 i
      rw [p.word_sum h.word] at hb
      exact h.qRowUpper (List.all_eq_true.mp hr.2 _ (R.get_mem i)) hb.2 hb.1
        (p.represents.injective hi))
  simp only [eval,qBound,BForm.real_total,Form.val_total,BForm.real_scale,
    Form.val_scale,Box.rat_x,Rat.cast_div,Rat.cast_natCast]
  exact hh

end Supports

theorem qMajor (p : Chart z) (hc : List.ofFn p.c = l.c) (hi : Function.Injective z)
    (hf : f.Fits p.t n) (ht : (f.t 0).x = 0) (hn : (f.t n).x = π)
    (h : f.qVerified l = true) :
    F p.slotsFn ≤ f.eval p.t (f.qBudget l) := by
  simp only [qVerified,Bool.and_eq_true] at h
  have hv : f.Supports p l.c := ⟨hc,hf,h.1.1.1,ht,hn⟩
  rw [qBudget,eval,BForm.real_add,Form.val_add,BForm.real_add,Form.val_add]
  refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (hv.qRowsUpper h.1.1.2 hi) (hv.added_nonneg h.1.2)) ?_
  rw [pivotCost,BForm.real_total,Form.val_total]
  apply sum_nonneg
  intro i _
  dsimp only [QPlan.base]
  rw [BForm.real_scale,Form.val_scale,Box.rat_x]
  have hj := of_decide_eq_true (List.all_eq_true.mp h.2 _ (l.C.get_mem i))
  exact mul_nonneg (by positivity) (f.pivot_nonneg p hc hf _ _ hj _)

theorem qExclude_lower (p : Chart z) (hc : List.ofFn p.c = l.c) (hi : Function.Injective z)
    (hf : f.Fits p.t n) (ht : (f.t 0).x = 0) (hn : (f.t n).x = π)
    (h : f.qVerified l = true) {μ : ℚ} {τ : Type*} [Fintype τ]
    {Z : Option (Fin d) → τ → ℤ} {b t : ℕ}
    (hm : (f.qBudget l).losing_lower (boxLevel n μ) Z b t = true) :
    F p.slotsFn < level n μ := by
  have hv : f.Supports p l.c := ⟨hc,hf,by
    simp only [qVerified,Bool.and_eq_true] at h
    exact h.1.1.1,ht,hn⟩
  rw [← boxLevel_x]
  exact (f.qMajor l p hc hi hf ht hn h).trans_lt
    (BForm.losing_lower_sound hm _ _ (Span.remainder_nonneg _ _ hv.valid))

end Frame

end Erdos1045.Sine
