module

public import Diameter.Defs
public import Diameter.SmallRow
import Diameter.BuildAfterSecantDispatchBase

/-!
# Exact constant terms for the reference configuration

At the reference chart the angle displacements vanish. For a unit price
the radius is one, so each nontrivial row recovers the corresponding log
distance, including its entire loss term.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Finset Fin.NatCast

namespace Span

variable {d k : ℕ}

private theorem at_zero (x : Span (Fin d)) : x.atX 0 = x.a := by
  simp [atX, dot]

private theorem loss_at_zero (A : Fin k → Span (Fin d)) (m : Fin k) (p : Piece (Fin d) (Fin k)) :
    actualLoss A 0 m p = refLoss A m p := by
  simp [actualLoss, refLoss, at_zero, Numerator.angle, dot]

private theorem c_val (f : Form (Fin d) (Fin k)) : f.c = Form.val 0 0 f := by
  simp [Form.val, dot, SecantMatrix.quad]

private theorem pay_zero (A : Fin k → Span (Fin d)) (i : Fin k) :
    Form.val 0 0 (pay A i) = 0 := by
  unfold pay
  split <;> simp [dot]

private theorem num_zero (A : Fin k → Span (Fin d)) (H : Numerator (Fin d) (Fin k)) :
    Form.val 0 0 (numeratorCost A H) = 0 := by
  cases hb : H.back <;> simp [numeratorCost, charge, rebate, pay_zero, dot, hb]

theorem arcCost_c {r : ℕ} (A : Fin k → Span (Fin d)) (i : Fin k)
    (P : Fin r → Piece (Fin d) (Fin k)) :
    (arcCost A i P 1).c =
      log (2 * sin (A i).a) + log (1 - ∑ j, refLoss A i (P j)) / 2 := by
  rw [c_val]
  simp [arcCost, radius, pieceCost, num_zero, sine, pay_zero, dot]

theorem crossCost_c (A : Fin k → Span (Fin d)) (i j : Fin k) :
    (crossCost A i j 1).c = log (1 - three (A i).a (A j).a) / 2 := by
  rw [c_val]
  simp [crossCost, radius, sine, pay_zero, dot]

end Span

namespace Frame.Supports

variable {n d k : ℕ} [NeZero n] {z : Fin n → ℂ} {p : Chart z} {f : Frame d k}
  {c : List ℕ} (h : f.Supports p c)
include h

theorem arc_exact {i j : Fin n} {l order : List ℕ} {m : Fin k} {P : List (Code k)}
    (ha : f.arcOK c i.val j.val l order m P = true)
    (hd : 0 < ‖p.slotsFn i - p.slotsFn j‖) (hx : f.shift p.t = 0) :
    (BSpan.arcCost f.angle m (fun a : Fin P.length => f.term (P.get a)) 1).real.c =
      log ‖p.slotsFn i - p.slotsFn j‖ := by
  have he := h.arc_eq ha
  simp only [hx, Span.at_zero, Span.loss_at_zero] at he
  have hD := mul_pos zero_lt_two (sin_pos_of_mem_Ioo (half_pi_mem (h.valid m).1))
  rw [BSpan.arc_real, Rat.cast_one, Span.arcCost_c]
  exact (log_loss hd hD he).2.symm

theorem cross_exact {i j : Fin n} {a b e : ℕ} {l r : Fin k}
    (hc : f.crossOK c i.val j.val a b e l r = true)
    (hd : 0 < ‖p.slotsFn i - p.slotsFn j‖) (hx : f.shift p.t = 0) :
    (BSpan.crossCost f.angle l r 1).real.c = log ‖p.slotsFn i - p.slotsFn j‖ := by
  have he := h.cross_eq hc
  simp only [hx, Span.at_zero] at he
  rw [BSpan.cross_real, Rat.cast_one, Span.crossCost_c]
  have ht := log_loss hd zero_lt_one
    (T := three (BSpan.tab f.angle l).a (BSpan.tab f.angle r).a) (by simpa using he)
  simpa only [log_one, zero_add] using ht.2.symm

theorem row_exact {u : Row k} (hu : f.rowOK c u = true)
    (hi : u.i < n) (hj : u.j < u.i) (hp : Function.Injective p.slotsFn)
    (hx : f.shift p.t = 0) (hw : u.tight = true) :
    (f.rowForm u).real.c = log ‖p.slotsFn u.i - p.slotsFn u.j‖ := by
  have h₁ : (u.i : Fin n).val = u.i := by simp [Fin.val_natCast, Nat.mod_eq_of_lt hi]
  have h₂ : (u.j : Fin n).val = u.j := by
    simp [Fin.val_natCast, Nat.mod_eq_of_lt (hj.trans hi)]
  have hn : (u.i : Fin n) ≠ (u.j : Fin n) := by
    intro he
    rw [he, h₂] at h₁
    omega
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr (hp.ne hn))
  simp only [Row.tight, Bool.and_eq_true, decide_eq_true_eq] at hw
  have hr : price u = 1 := by norm_num [price, hw.1]
  unfold rowForm
  unfold rowOK at hu
  cases hm : u.method with
  | arc l order m P =>
    rw [hm] at hu
    rw [hr]
    exact h.arc_exact (l := l) (order := order) (by rw [h₁,h₂]; exact hu) hd hx
  | cross a b e l r =>
    rw [hm] at hu
    rw [hr]
    exact h.cross_exact (a := a) (b := b) (e := e) (by rw [h₁,h₂]; exact hu) hd hx
  | trivial =>
    have hbad := hw.2
    simp [hm] at hbad

theorem rows_exact {R : List (Row k)} {den : ℕ} (hr : f.rowsOK c R den = true)
    (hi : Function.Injective z) (hx : f.shift p.t = 0) (hw : R.all Row.tight = true) :
    (f.bound R den).real.c = F p.slotsFn := by
  rw [rowsOK, Bool.and_eq_true] at hr
  have hc := p.covers_sound h.word R Row.i Row.j Row.w den hr.1
  rw [hc.sum_eq, bound, BForm.real_total]
  simp only [Form.total, BForm.real_scale, Form.scale, Box.rat_x, Rat.cast_div, Rat.cast_natCast]
  refine sum_congr rfl fun i _ => ?_
  have hb := CoversTest.bounds hr.1 i
  rw [p.word_sum h.word] at hb
  rw [h.row_exact (List.all_eq_true.mp hr.2 _ (R.get_mem i)) hb.2 hb.1
    (p.represents.injective hi) hx (List.all_eq_true.mp hw _ (R.get_mem i))]
  rfl

end Frame.Supports

end Erdos1045.Sine
