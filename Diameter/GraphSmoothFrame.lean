module

public import Diameter.GraphSmoothBox

/-!
# Interval data for the smooth comparison in a frame
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Finset

variable {n d k : ℕ}

namespace SmoothBox

def cost (n : ℕ) (c : List ℕ) (e : ℕ → ℚ) (t : ℕ → Box)
    (v : ℕ → ℕ → Fin d → Box) : BForm d k :=
  let D := dist n e t
  BForm.const (D.log / Box.exactRat 2) +
    totalRange n fun l => totalRange l fun j =>
      term c j l (e j * e l) (t l - t j) D (v j l)

def useCurve (c : List ℕ) (e : ℕ → ℚ) (t : ℕ → Box) (j l : ℕ) : Bool :=
  near (t l - t j) (endpoint c j l (e j * e l))

theorem cost_val (x : Fin d → ℝ) (u : Fin k → ℝ)
    (n : ℕ) (c : List ℕ) (e : ℕ → ℚ) (t : ℕ → Box) (v : ℕ → ℕ → Fin d → Box)
    (hD : 0 < (dist n e t).x) :
    Form.val x u (cost n c e t v).real =
      Form.val x u (Smooth.cost n c (fun j => (e j : ℝ)) (fun j => (t j).x)
        (fun j l a => (v j l a).x) (useCurve c e t)) := by
  simp only [cost,Smooth.cost,BForm.real_add,BForm.real_const,Form.val_add,Form.val_const,
    Box.div_x,Box.log_x,Box.rat_x,Rat.cast_ofNat,dist_x,totalRange_val,Form.val_total]
  congr 1
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
  rw [term_real _ _ _ _ _ _ _ hD,Rat.cast_mul,dist_x,Box.sub_x]
  rfl

end SmoothBox

namespace Frame

variable (f : Frame d k) {c : List ℕ}

def smoothOK (c : List ℕ) (i j : ℕ) (r : ℚ) : Bool :=
  Box.lt 0 (SmoothBox.dist c.sum (SmoothBox.E c i j r) f.t) &&
    decide (∀ l : Fin c.sum, ∀ a : Fin l.val,
      Box.le (f.t a.val) (f.t l.val) = true ∧
      Box.le (f.t l.val - f.t a.val) Box.pi = true)

def smoothForm (c : List ℕ) (i j : ℕ) (r : ℚ) : BForm d k :=
  SmoothBox.cost c.sum c (SmoothBox.E c i j r) f.t
    (fun j l a => f.row l a - f.row j a)

variable {f} [NeZero n] {z : Fin n → ℂ} {p : Chart z}

theorem Supports.smooth_upper (h : f.Supports p c) {i j : Fin n} {r : ℚ}
    (ha : f.smoothOK c i.val j.val r = true)
    (hd : 0 < ‖p.slotsFn i - p.slotsFn j‖) :
    log ‖p.slotsFn i - p.slotsFn j‖ ≤
      Form.val (f.shift p.t) (Span.remainder (BSpan.tab f.angle) (f.shift p.t))
        (f.smoothForm c i.val j.val r).real := by
  let e := SmoothBox.E c i.val j.val r
  have he : (fun a => (e a : ℝ)) = Smooth.E c i.val j.val (r:ℝ) :=
    funext (SmoothBox.E_cast _ _ _ _)
  have hs := p.word_sum h.word
  unfold smoothOK at ha
  rw [hs] at ha
  obtain ⟨hD,hb⟩ := Bool.and_eq_true_iff.mp ha
  have hD' : 0 < (SmoothBox.dist n e f.t).x := Box.lt_sound hD
  rw [smoothForm,hs,SmoothBox.cost_val _ _ _ _ _ _ _ hD',he]
  rw [SmoothBox.dist_x,he] at hD'
  refine p.smooth_bound h.word i j r _ _ _ _ _ hd hD' ?_ ?_
  · intro a l hal hln
    obtain ⟨h₁,h₂⟩ := of_decide_eq_true hb ⟨l,hln⟩ ⟨a,hal⟩
    exact ⟨sub_nonneg.mpr (Box.le_sound h₁),Box.le_sound h₂⟩
  intro a l hal hln
  rw [h.fits l hln.le,h.fits a (hal.trans hln).le]
  simp only [dot,Box.sub_x,sub_mul,sum_sub_distrib]
  ring

end Frame

end Erdos1045.Sine
