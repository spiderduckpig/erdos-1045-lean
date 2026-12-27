module

public import Diameter.SmallFrame
public import Diameter.SaturationSineLegal
public import Diameter.SaturationSineCap
public import Diameter.SaturationSineDecode

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Set Finset

variable {n d k : ℕ} [NeZero n] {z : Fin n → ℂ} {c : List ℕ}

/-- Addresses of the three elementary spans and the two exact expansions
used in one skipped-gap term. -/
structure Code (k : ℕ) where
  l : Fin k
  r : Fin k
  g : Fin k
  main : Span.Mix (Fin k)
  m : ℕ
  back : Span.Mix (Fin k)

namespace Frame

variable (f : Frame d k)

def labels (L : Span.Mix (Fin k)) : AngleTerms :=
  L.map fun u => ((f.keys u.1).slots,u.2)

def piece (p : Code k) : ArcPiece :=
  ⟨(f.keys p.l).slots,(f.keys p.r).slots,(f.keys p.g).slots,f.labels p.main⟩

def weighted (L : Span.Mix (Fin k)) (v : Fin k → Box) : Box :=
  Box.sum fun i : Fin L.length => Box.exactRat L[i].2 * v L[i].1

theorem weighted_x (L : Span.Mix (Fin k)) (v : Fin k → Box) :
    (weighted L v).x = Span.mix L (fun i => (v i).x) := by
  simp [weighted,Span.mix]

def num (p : Code k) : BH d k :=
  ⟨weighted p.main (fun i => (f.angle i).a),Box.pi * Box.exactRat p.m / Box.exactRat 6,
    fun j => weighted p.main (fun i => (f.angle i).v j),
    p.main,if p.m < 6 then none else some p.back⟩

def term (p : Code k) : BP d k := ⟨p.l,p.r,p.g,f.num p⟩

def frameOK (c : List ℕ) := decide (∀ i,
  legal c (f.keys i).slots (f.keys i).single (f.keys i).fixed = true ∧ f.smallKey i = true)

def codeOK (c : List ℕ) (p : Code k) :=
  capOk c (f.labels p.main) p.m (f.labels p.back) &&
    Box.lt 0 (f.num p).a && Box.lt (f.num p).a Box.pi

structure Supports (p : Chart z) (c : List ℕ) : Prop where
  word : List.ofFn p.c = c
  fits : f.Fits p.t n
  check : f.frameOK c = true
  start : (f.t 0).x = 0
  finish : (f.t n).x = π

variable {f} {p : Chart z} (h : f.Supports p c)

namespace Supports

include h

theorem legal_key (i : Fin k) :
    (f.keys i).slots.Nodup ∧ (f.keys i).slots ≠ [] ∧ (∀ j ∈ (f.keys i).slots, j < n) ∧
    0 < p.keyS (f.keys i).slots ∧
    p.keyS (f.keys i).slots ≤ (if (f.keys i).single then π/6 else π/3) ∧
    ((f.keys i).fixed = true → p.keyS (f.keys i).slots = π/6) :=
  p.legal_sound h.word _ _ _ ((of_decide_eq_true h.check) i).1

theorem measured (i : Fin k) :
    (BSpan.tab f.angle i).atX (f.shift p.t) = p.keyS (f.keys i).slots :=
  f.angle_eq p h.fits i (h.legal_key i).1 (h.legal_key i).2.2.1

theorem valid (i : Fin k) : (BSpan.tab f.angle i).Valid (f.shift p.t) := by
  have hl := h.legal_key i
  exact f.smallKey_sound i ((of_decide_eq_true h.check) i).2 _
    (by rw [h.measured]; exact hl.2.2.2.1) (by rw [h.measured]; exact hl.2.2.2.2.1)

theorem reference (i : Fin k) :
    (BSpan.tab f.angle i).a =
    keyAt (fun j => (f.t (j+1)).x - (f.t j).x) (f.keys i).slots := by
  rw [keyAt,List.sum_toFinset _ (h.legal_key i).1,list_sum]
  simp [BSpan.tab,BSpan.real,angle,scalar,q]

theorem atMix (L : Span.Mix (Fin k)) :
    ((f.labels L).map fun u => (u.2:ℝ) * p.keyS u.1).sum =
      Span.mix L (fun i => (BSpan.tab f.angle i).atX (f.shift p.t)) := by
  rw [labels,List.map_map,list_sum]
  simp only [Span.mix,Function.comp_apply,h.measured,List.get_eq_getElem]
  rfl

theorem refMix (L : Span.Mix (Fin k)) :
    ((f.labels L).map fun u => (u.2:ℝ) *
      keyAt (fun j => (f.t (j+1)).x - (f.t j).x) u.1).sum =
    Span.mix L (fun i => (BSpan.tab f.angle i).a) := by
  rw [labels,List.map_map,list_sum]
  simp only [Span.mix,Function.comp_apply,h.reference,List.get_eq_getElem]
  rfl

omit h in
theorem num_mix (f : Frame d k) (r : Code k) (x : Fin d → ℝ) :
    (f.num r).real.angle x =
      Span.mix r.main (fun i => (BSpan.tab f.angle i).atX x) := by
  simp only [Span.Numerator.angle,BH.real,num,weighted_x,Span.mix,BSpan.tab,
    BSpan.real,Span.atX,dot,mul_add,sum_add_distrib,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm (s := (univ : Finset (Fin d))) (t := (univ : Finset (Fin r.main.length)))]

theorem num_valid (r : Code k) (hr : f.codeOK c r = true) :
    (f.num r).real.Valid (BSpan.tab f.angle) (f.shift p.t) := by
  simp only [codeOK,Bool.and_eq_true] at hr
  have haa := Box.lt_sound hr.1.2
  have hab := Box.lt_sound hr.2
  have hz := p.cap_sound h.word _ _ _ hr.1.1
  dsimp only at hz
  rw [h.atMix,h.atMix,← num_mix f r] at hz
  have he : (f.num r).real.a = Span.mix r.main (fun i => (BSpan.tab f.angle i).a) :=
    weighted_x r.main (fun i => (f.angle i).a)
  refine ⟨⟨haa,hab⟩,hz.1,he.symm,(num_mix f r _).symm,?_⟩
  have hb : (f.num r).real.back = if r.m < 6 then none else some r.back := rfl
  rw [hb]
  by_cases hm : r.m < 6
  · rw [ite_eq_left hm] at hz ⊢
    have hcap : (f.num r).real.b = π*(r.m:ℝ)/6 := by simp [BH.real,num]
    have hu : (r.m:ℝ) < 6 := by exact_mod_cast hm
    exact ⟨⟨hz.1.1.trans_le (hz.2.trans_eq hcap.symm),by rw [hcap]; nlinarith [pi_pos]⟩,
      hz.2.trans_eq hcap.symm⟩
  · rw [ite_eq_right hm] at hz ⊢
    have ht := cap_reference hr.1.1 (le_of_not_gt hm) (fun i => (f.t i).x)
      h.start (by rw [p.word_sum h.word]; exact h.finish)
    rw [h.refMix,h.refMix,← he] at ht
    exact ⟨ht,hz.2⟩

theorem term_val (i : Fin k) (r : Code k) :
    Span.actualLoss (BSpan.tab f.angle) (f.shift p.t) i (f.term r).real =
      (f.piece r).value p.keyS (f.keys i).slots := by
  simp only [Span.actualLoss,Span.Piece.value,term,BP.real,piece,ArcPiece.value,
    ArcPiece.angle,h.measured,num_mix,h.atMix]

end Supports
end Frame

end Erdos1045.Sine
