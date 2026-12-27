module

public import Diameter.SmallBound
import Diameter.BuildAfterSaturationPackRadix

@[expose] public section

namespace Erdos1045.Sine.Fast

variable {α : Type*}

def columnTotal (j w : α → ℕ) (b : ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => (if j x = b then w x else 0) + columnTotal j w b xs

theorem columnTotal_filter (i j w : α → ℕ) (a b : ℕ) (R : List α) :
    columnTotal j w b (R.filter fun u => i u == a) = pairTotal i j w a b R := by
  induction R with
  | nil => rfl
  | cons u R ih =>
    by_cases h : i u = a
    · simp [List.filter_cons,h,columnTotal,pairTotal,ih]
    · simp [List.filter_cons,h,columnTotal,pairTotal,ih]

/-- First filter all rows with the same first index, then count by second
index. A full unit of weight needs no contact calculation. -/
def covers (c : List ℕ) (R : List α) (i j w : α → ℕ) (den : ℕ) : Bool :=
  (decide (0 < den) && R.all (fun u => decide (j u < i u ∧ i u < c.sum))) &&
    (List.range c.sum).all fun a =>
      let U := R.filter fun u => i u == a
      (List.range a).all fun b => (columnTotal j w b U == den) || Contact c a b

theorem covers_sound {c : List ℕ} {R : List α} {i j w : α → ℕ} {den : ℕ}
    (h : covers c R i j w den = true) : CoversTest c R i j w den = true := by
  simp only [covers,CoversTest,columnTotal_filter,Bool.or_comm] at h ⊢
  exact h

variable {c K l : List ℕ} {a b i j : ℕ}

/-- The containing block of the previous slot is a witness for the next step. -/
def step (c : List ℕ) (a b : ℕ) : Bool :=
  let k := a % c.sum
  let r := Coeff.block c k
  let high := (c.take (r+1)).sum
  decide (r < c.length) && decide ((c.take r).sum ≤ k ∧ k < high ∧
    b % c.sum = if k+1 < high then k+1 else (c.take ((r+2) % c.length)).sum)

theorem step_sound (h : step c a b = true) : arcStep c a b = true := by
  simp only [step,Bool.and_eq_true] at h
  unfold arcStep
  exact List.any_eq_true.mpr ⟨Coeff.block c (a % c.sum),
    List.mem_range.mpr (of_decide_eq_true h.1),h.2⟩

def steps (c l : List ℕ) : Bool :=
  (List.range l.length).all fun k =>
    decide (slot l k < slot l 0 + c.sum) &&
      if k+1 < l.length then
        decide (slot l k < slot l (k+1)) && step c (slot l k) (slot l (k+1))
      else true

theorem steps_sound (h : steps c l = true) : arcSteps c l = true := by
  unfold steps at h
  unfold arcSteps
  apply List.all_eq_true.mpr
  intro k hk
  have ht := List.all_eq_true.mp h k hk
  by_cases hb : k+1 < l.length
  · simp only [if_pos hb,Bool.and_eq_true] at ht ⊢
    exact ⟨ht.1,ht.2.1,step_sound ht.2.2⟩
  simpa only [if_neg hb] using ht

def arc (c : List ℕ) (i j : ℕ) (l : List ℕ) :=
  decide (0 < l.length ∧ l.length < c.sum) &&
    steps c l && (arcEnds c i j l || arcEnds c j i l)

theorem arc_sound (h : arc c i j l = true) : Arc c i j l = true := by
  simp only [arc,Arc,Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1,steps_sound h.1.2⟩,h.2⟩

/-- A hint gives either the containing block, or the slot where the
cyclic lift of a nonsingle key starts. -/
def legalHint (c K : List ℕ) (single fixed : Bool) (a : ℕ) : Bool :=
  decide (K.Nodup ∧ K ≠ []) && K.all (fun k => decide (k < c.sum)) &&
  if single || fixed then
    decide (a < c.length) && decide (K.toFinset ⊆ wordBlock c a ∧
      (fixed = true → c.length = 3 ∧ K.toFinset = wordBlock c a))
  else
    let l := liftKey c.sum K a
    decide (a ∈ K) && steps c l && decide (arcKey c.sum l 0 l.length = K)

theorem legalHint_sound {single fixed : Bool} (h : legalHint c K single fixed a = true) :
    legal c K single fixed = true := by
  rw [legalHint,Bool.and_eq_true] at h
  rw [legal,Bool.and_eq_true]
  refine ⟨h.1,?_⟩
  by_cases hb : (single || fixed) = true
  · have ht := h.2
    rw [if_pos hb,Bool.and_eq_true] at ht
    rw [Bool.or_eq_true]
    exact .inl (List.any_eq_true.mpr
      ⟨a,List.mem_range.mpr (of_decide_eq_true ht.1),ht.2⟩)
  have ht := h.2
  simp only [if_neg hb,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hk : keyArc c K = true := List.any_eq_true.mpr ⟨a,ht.1.1,
    Bool.and_eq_true_iff.mpr ⟨steps_sound ht.1.2,decide_eq_true ht.2⟩⟩
  cases single <;> cases fixed <;> simp_all

end Erdos1045.Sine.Fast

noncomputable section

namespace Erdos1045.Sine.Frame

variable {d k : ℕ} (f : Frame d k)

def keysAt (c : List ℕ) (hints : Fin k → ℕ) := decide (∀ i,
  Fast.legalHint c (f.keys i).slots (f.keys i).single (f.keys i).fixed (hints i) = true ∧
  f.smallKey i = true)

theorem keysAt_sound {c : List ℕ} {hints : Fin k → ℕ} (h : f.keysAt c hints = true) :
    f.frameOK c = true := by
  unfold frameOK
  apply decide_eq_true
  intro i
  have hh := (of_decide_eq_true h) i
  exact ⟨Fast.legalHint_sound hh.1,hh.2⟩

def fastArc (c : List ℕ) (i j : ℕ) (l order : List ℕ) (m : Fin k) (P : List (Code k)) :=
  Fast.arc c i j l && GapOrder l order &&
  decide ((f.keys m).slots = arcKey c.sum l 0 l.length) &&
  decide (P.map f.piece = Pieces c.sum l order) &&
  P.all (f.codeOK c) &&
  Box.lt (BSpan.tLoss f.angle m (fun i : Fin P.length => f.term (P.get i))) 1

theorem fastArc_sound {c : List ℕ} {i j : ℕ} {l order : List ℕ} {m : Fin k}
    {P : List (Code k)} (h : f.fastArc c i j l order m P = true) :
    f.arcOK c i j l order m P = true := by
  simp only [fastArc,arcOK,Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨⟨Fast.arc_sound h.1.1.1.1.1,h.1.1.1.1.2⟩,h.1.1.1.2⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩

def fastRow (c : List ℕ) (u : Row k) :=
  match u.method with
  | .arc l order m P => f.fastArc c u.i u.j l order m P
  | .cross a b e l r => f.crossOK c u.i u.j a b e l r
  | .trivial => true

theorem fastRow_sound {c : List ℕ} {u : Row k} (h : f.fastRow c u = true) :
    f.rowOK c u = true := by
  unfold fastRow at h
  unfold rowOK
  cases hm : u.method with
  | arc l order m P =>
    rw [hm] at h
    exact f.fastArc_sound h
  | cross a b e l r =>
    rw [hm] at h
    exact h
  | trivial => rfl

def rowsAt (c : List ℕ) (R : List (Row k)) (den : ℕ) :=
  Fast.covers c R Row.i Row.j Row.w den && R.all (f.fastRow c)

theorem rowsAt_sound {c : List ℕ} {R : List (Row k)} {den : ℕ}
    (h : f.rowsAt c R den = true) : f.rowsOK c R den = true := by
  simp only [rowsAt,rowsOK,Bool.and_eq_true,List.all_eq_true] at h ⊢
  exact ⟨Fast.covers_sound h.1,fun u hu => f.fastRow_sound (h.2 u hu)⟩

def checkedAt (l : Plan k) (hints : Fin k → ℕ) :=
  f.keysAt l.c hints && f.rowsAt l.c l.R l.den && l.A.all f.bonusOK &&
  l.C.all (fun p => decide (p.j ≤ l.c.length))

theorem checkedAt_sound {l : Plan k} {hints : Fin k → ℕ} (h : f.checkedAt l hints = true) :
    f.verified l = true := by
  simp only [checkedAt,verified,basicOK,Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨f.keysAt_sound h.1.1.1,f.rowsAt_sound h.1.1.2⟩,h.1.2⟩,h.2⟩

end Erdos1045.Sine.Frame
