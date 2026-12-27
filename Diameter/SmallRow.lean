module

public import Diameter.SmallFrameCap
public import Diameter.GraphCovers
public import Diameter.GraphPairs
public import Diameter.SaturationSineCertificate

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Finset Fin.NatCast

inductive Method (k : ℕ)
  | arc (l order : List ℕ) (i : Fin k) (pieces : List (Code k))
  | cross (a b e : ℕ) (i j : Fin k)
  | trivial

structure Row (k : ℕ) where
  i : ℕ
  j : ℕ
  w : ℕ
  r : ℕ
  method : Method k

def Row.tight {k : ℕ} (u : Row k) : Bool :=
  decide (u.r = 100) && (match u.method with | .trivial => false | _ => true)

namespace Frame

variable {n d k : ℕ} [NeZero n] {z : Fin n → ℂ} {c : List ℕ}
variable (f : Frame d k)

def arcOK (c : List ℕ) (i j : ℕ) (l order : List ℕ) (m : Fin k) (P : List (Code k)) :=
  Arc c i j l && GapOrder l order &&
  decide ((f.keys m).slots = arcKey c.sum l 0 l.length) &&
  decide (P.map f.piece = Pieces c.sum l order) &&
  P.all (f.codeOK c) &&
  Box.lt (BSpan.tLoss f.angle m (fun i : Fin P.length => f.term (P.get i))) 1

def crossOK (c : List ℕ) (i j a b e : ℕ) (l r : Fin k) :=
  Cross c i j a b e &&
    decide (a ≤ b ∧ b ≤ e ∧ e ≤ a+c.sum) &&
    decide ((f.keys l).slots = slotKey c.sum (Ico a b) ∧
      (f.keys r).slots = slotKey c.sum (Ico b e)) &&
    (f.keys l).single && (f.keys r).single &&
    Box.lt ((f.angle l).a+(f.angle r).a) (Box.pi / Box.exactRat 2) &&
    Box.lt (BSpan.crossT f.angle l r) 1

def rowOK (c : List ℕ) (u : Row k) :=
  match u.method with
  | .arc l order m P => f.arcOK c u.i u.j l order m P
  | .cross a b e l r => f.crossOK c u.i u.j a b e l r
  | .trivial => true

def price (u : Row k) : ℚ := (u.r:ℚ)/100

def rowForm (u : Row k) : BForm d k :=
  match u.method with
  | .arc _ _ m P =>
      BSpan.arcCost f.angle m (fun i : Fin P.length => f.term (P.get i)) (price u)
  | .cross _ _ _ l r => BSpan.crossCost f.angle l r (price u)
  | .trivial => 0

def rowsOK (c : List ℕ) (R : List (Row k)) (den : ℕ) :=
  CoversTest c R Row.i Row.j Row.w den && R.all (f.rowOK c)

def bound (R : List (Row k)) (den : ℕ) : BForm d k :=
  BForm.total fun i : Fin R.length =>
    BForm.scale (Box.exactRat ((R.get i).w / (den:ℚ))) (f.rowForm (R.get i))

def eval (t : ℕ → ℝ) (b : BForm d k) :=
  Form.val (f.shift t) (Span.remainder (BSpan.tab f.angle) (f.shift t)) b.real

variable {f} {p : Chart z}

namespace Supports

variable (h : f.Supports p c)
include h

theorem arc_eq {i j : Fin n} {l order : List ℕ} {m : Fin k} {P : List (Code k)}
    (ha : f.arcOK c i.val j.val l order m P = true) :
    ‖p.slotsFn i-p.slotsFn j‖^2 =
    (2 * sin ((BSpan.tab f.angle m).atX (f.shift p.t)))^2 *
    (1-∑ a : Fin P.length, Span.actualLoss (BSpan.tab f.angle) (f.shift p.t) m
      (f.term (P.get a)).real) := by
  simp only [arcOK,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨⟨he,ho⟩,hm⟩,hr⟩,_⟩,_⟩ := ha
  have hw := p.word_sum h.word
  rw [hw] at hm hr
  have hs := (p.skipped_sound h.word i j l order he ho).2.1
  rw [hs,h.measured,arcLoss,← hr,List.map_map,list_sum,← hm]
  simp only [Function.comp_apply,h.term_val]

theorem arc_upper {i j : Fin n} {l order : List ℕ} {m : Fin k} {P : List (Code k)}
    (ha : f.arcOK c i.val j.val l order m P = true)
    (hd : 0 < ‖p.slotsFn i-p.slotsFn j‖) {r : ℚ} (hr : 0 ≤ (r:ℝ)) :
    log ‖p.slotsFn i-p.slotsFn j‖ ≤
      f.eval p.t (BSpan.arcCost f.angle m (fun a : Fin P.length => f.term (P.get a)) r) := by
  have he := h.arc_eq ha
  simp only [arcOK,Bool.and_eq_true] at ha
  have hl := Box.lt_sound ha.2
  rw [BSpan.tLoss_x,Box.one_x] at hl
  rw [eval,BSpan.arc_real]
  exact Span.val_arc _ _ m _ hr hd h.valid (fun a =>
    h.num_valid _ (List.all_eq_true.mp ha.1.2 _ (P.get_mem a))) hl he

theorem cross_eq {i j : Fin n} {a b e : ℕ} {l r : Fin k}
    (hc : f.crossOK c i.val j.val a b e l r = true) :
    ‖p.slotsFn i-p.slotsFn j‖^2 =
      1-three ((BSpan.tab f.angle l).atX (f.shift p.t))
        ((BSpan.tab f.angle r).atX (f.shift p.t)) := by
  simp only [crossOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨he,⟨hab,hbe,hspan⟩⟩,⟨hl,hr⟩⟩,_⟩,_⟩,_⟩,_⟩ := hc
  rw [p.word_sum h.word] at hspan hl hr
  rw [h.measured,h.measured,hl,hr,
    p.keyS_slotKey (a := a) (K := Ico a b) (Ico_subset_Ico le_rfl (hbe.trans hspan)),
    p.keyS_slotKey (a := a) (K := Ico b e) (Ico_subset_Ico hab hspan)]
  have H := p.cross_sound h.word i j a b e he
  simp only [Chart.slotsFn] at H ⊢
  exact p.three_chord hab hbe H

theorem cross_upper {i j : Fin n} {a b e : ℕ} {l r : Fin k}
    (hc : f.crossOK c i.val j.val a b e l r = true)
    (hd : 0 < ‖p.slotsFn i-p.slotsFn j‖) {q : ℚ} (hq : 0 ≤ (q:ℝ)) :
    log ‖p.slotsFn i-p.slotsFn j‖ ≤ f.eval p.t (BSpan.crossCost f.angle l r q) := by
  have he := h.cross_eq hc
  simp only [crossOK,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨_,hl⟩,hr⟩,hu⟩,ht⟩ := hc
  have hh := Box.lt_sound hu
  simp only [Box.add_x,Box.div_x,Box.pi_x,Box.rat_x,Rat.cast_ofNat] at hh
  have hT := Box.lt_sound ht
  rw [BSpan.crossT_x,Box.one_x] at hT
  rw [eval,BSpan.cross_real]
  apply Span.val_cross _ _ l r hq hd h.valid hh _ hT he
  rw [h.measured,h.measured]
  have hl' := (h.legal_key l).2.2.2.2.1
  have hr' := (h.legal_key r).2.2.2.2.1
  rw [ite_eq_left hl] at hl'
  rw [ite_eq_left hr] at hr'
  linarith

theorem row_upper {u : Row k} (hu : f.rowOK c u = true)
    (hi : u.i < n) (hj : u.j < u.i) (hp : Function.Injective p.slotsFn) :
    log ‖p.slotsFn u.i - p.slotsFn u.j‖ ≤ f.eval p.t (f.rowForm u) := by
  have h₁ : (u.i : Fin n).val = u.i := by simp [Fin.val_natCast,Nat.mod_eq_of_lt hi]
  have h₂ : (u.j : Fin n).val = u.j := by simp [Fin.val_natCast,Nat.mod_eq_of_lt (hj.trans hi)]
  have hn : (u.i : Fin n) ≠ (u.j : Fin n) := by
    intro he
    rw [he,h₂] at h₁
    omega
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr (hp.ne hn))
  have hr : 0 ≤ (price u : ℝ) := by unfold price; positivity
  unfold rowForm
  unfold rowOK at hu
  cases hm : u.method with
  | arc l order m P =>
    rw [hm] at hu
    exact h.arc_upper (l := l) (order := order) (by rw [h₁,h₂]; exact hu) hd hr
  | cross a b e l r =>
    rw [hm] at hu
    exact h.cross_upper (a := a) (b := b) (e := e) (by rw [h₁,h₂]; exact hu) hd hr
  | trivial =>
    rw [eval,BForm.real_zero,Form.val_zero]
    apply log_nonpos hd.le
    exact p.dist_le_one _ _

theorem rows_upper {R : List (Row k)} {den : ℕ} (hr : f.rowsOK c R den = true)
    (hi : Function.Injective z) :
    F p.slotsFn ≤ f.eval p.t (f.bound R den) := by
  rw [rowsOK,Bool.and_eq_true] at hr
  have hc := p.covers_sound h.word R Row.i Row.j Row.w den hr.1
  have hh := hc.upper (fun i _ => by positivity)
    (f := fun i => f.eval p.t (f.rowForm (R.get i))) (fun i _ => by
      have hb := CoversTest.bounds hr.1 i
      rw [p.word_sum h.word] at hb
      exact h.row_upper (List.all_eq_true.mp hr.2 _ (R.get_mem i)) hb.2 hb.1
        (p.represents.injective hi))
  simp only [eval,bound,BForm.real_total,Form.val_total,BForm.real_scale,
    Form.val_scale,Box.rat_x,Rat.cast_div,Rat.cast_natCast]
  exact hh

end Supports
end Frame

end Erdos1045.Sine
