module

public import Diameter.GraphQ
public import Diameter.SmallWinner

/-!
# Exactness of smooth chord costs at the stationary reference
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Finset Fin.NatCast

variable {n d k : ℕ} [NeZero n] {z : Fin n → ℂ} {p : Chart z}
  {f : Frame d k} {c : List ℕ}

def QRow.tight (u : QRow k) : Bool :=
  match u.shift with
  | none => u.row.tight
  | some _ => true

def QPlan.tight (l : QPlan k) : Bool := l.R.all QRow.tight && l.base.tight

namespace SmoothBox

theorem term_c (c : List ℕ) (j l : ℕ) (q : ℚ) (a D : Box) (v : Fin d → Box) :
    (term c j l q a D v : BForm d k).real.c = 0 := by
  by_cases h : q = 0
  · rw [term,ite_eq_left h,BForm.real_zero]; rfl
  rw [term,ite_eq_right h,BForm.real_scale,BForm.real_add,BForm.real_scale,
    BForm.real_scale,BForm.real_lin,BForm.real_sq]
  change _ * (_ * (0:ℝ) + _ * 0) = 0
  ring

theorem cost_c (n : ℕ) (c : List ℕ) (e : ℕ → ℚ) (t : ℕ → Box)
    (v : ℕ → ℕ → Fin d → Box) :
    (cost n c e t v : BForm d k).real.c = log (dist n e t).x / 2 := by
  simp only [cost,BForm.real_add,BForm.real_const,totalRange,BForm.real_total]
  change ((dist n e t).log / Box.exactRat 2).x +
    (∑ l : Fin n, ∑ j : Fin l.val,
      (term c j.val l.val (e j.val * e l.val) (t l.val - t j.val) (dist n e t)
        (v j.val l.val) : BForm d k).real.c) = _
  simp [term_c]

end SmoothBox

namespace Frame.Supports

variable (h : f.Supports p c)
include h

theorem smooth_exact (i j : Fin n) (r : ℚ) (hx : f.shift p.t = 0) :
    (f.smoothForm c i.val j.val r).real.c = log ‖p.slotsFn i - p.slotsFn j‖ := by
  have he : (fun a => (SmoothBox.E c i.val j.val r a : ℝ)) =
      Smooth.E c i.val j.val (r:ℝ) :=
    funext (SmoothBox.E_cast _ _ _ _)
  have ht (a) (ha : a ∈ range n) : (f.t a).x = p.t a := by
    rw [h.fits a (mem_range.mp ha).le]
    simp [hx,dot]
  have hr : (∑ a ∈ range n, (Smooth.E c i.val j.val (r:ℝ) a : ℂ) * ray (f.t a).x) =
      p.slotsFn i - p.slotsFn j := by
    rw [← p.chord_closed h.word i j (r:ℝ)]
    exact sum_congr rfl fun a ha => by rw [ht a ha]
  rw [smoothForm,p.word_sum h.word,SmoothBox.cost_c,SmoothBox.dist_x,he,
    Smooth.dist_eq_norm,hr,log_pow]
  norm_num

theorem qRowExact {u : QRow k} (hu : f.qRowOK c u = true)
    (hi : u.i < n) (hj : u.j < u.i) (hp : Function.Injective p.slotsFn)
    (hx : f.shift p.t = 0) (hw : u.tight = true) :
    (f.qRowForm c u).real.c = log ‖p.slotsFn u.i - p.slotsFn u.j‖ := by
  unfold qRowForm
  unfold qRowOK at hu
  unfold QRow.tight at hw
  cases hm : u.shift with
  | none =>
    rw [hm] at hu hw
    exact h.row_exact (u := u.row) hu hi hj hp hx hw
  | some r =>
    have h₁ : (u.i : Fin n).val = u.i := by simp [Fin.val_natCast,Nat.mod_eq_of_lt hi]
    have h₂ : (u.j : Fin n).val = u.j := by simp [Fin.val_natCast,Nat.mod_eq_of_lt (hj.trans hi)]
    have he := h.smooth_exact u.i u.j r hx
    rw [h₁,h₂] at he
    exact he

theorem qRowsExact {R : List (QRow k)} {den : ℕ} (hr : f.qRowsOK c R den = true)
    (hi : Function.Injective z) (hx : f.shift p.t = 0) (hw : R.all QRow.tight = true) :
    (f.qBound c R den).real.c = F p.slotsFn := by
  rw [qRowsOK,Bool.and_eq_true] at hr
  have hc := p.covers_sound h.word R QRow.i QRow.j QRow.w den hr.1
  rw [hc.sum_eq,qBound,BForm.real_total]
  simp only [Form.total,BForm.real_scale,Form.scale,Box.rat_x,Rat.cast_div,Rat.cast_natCast]
  refine sum_congr rfl fun i _ => ?_
  have hb := CoversTest.bounds hr.1 i
  rw [p.word_sum h.word] at hb
  rw [h.qRowExact (List.all_eq_true.mp hr.2 _ (R.get_mem i)) hb.2 hb.1
    (p.represents.injective hi) hx (List.all_eq_true.mp hw _ (R.get_mem i))]
  rfl

end Frame.Supports
end Erdos1045.Sine
