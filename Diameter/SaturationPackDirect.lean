module

public import Diameter.SaturationPackVec
public import Diameter.SaturationPackCache

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Radix

variable {d k n : ℕ} {α : Type*}

namespace Radix.Vec

def collect (f : α → Vec d) : List α → Vec d
  | [] => 0
  | a :: L => f a + collect f L

theorem collect_v (f : α → Vec d) (L : List α) (j : Fin d) :
    (collect f L).v j = (L.map fun a => (f a).v j).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [collect, v_add, ih,List.map_cons,List.sum_cons]

theorem Models.add {u v : Vec d} {a b : Fin d → Box} (hu : u.Models a)
    (hv : v.Models b) : (u+v).Models (fun i => a i + b i) := by
  intro i
  rw [v_add,Int.cast_add,hu i,hv i,Box.add_x,mul_add]

end Radix.Vec

namespace Frame

variable (f : Frame d k) (l : Plan k)

def basisVec (K : List ℕ) : Vec d :=
  Vec.collect (fun i => Vec.unit (f.coord (i+1)) - Vec.unit (f.coord i)) K

theorem basisVec_models (K : List ℕ) : (f.basisVec K).Models (f.basis K) := by
  intro j
  rw [basisVec,Vec.collect_v,list_sum]
  simp only [basis,v,Box.div_x,Box.sum_x,Box.sub_x,Box.rat_x,Rat.cast_ofNat,
    Vec.v_sub,Int.cast_sum,Int.cast_sub,unit_row]
  ring

def keyVec := table (fun i => f.basisVec (f.keys i).slots)

theorem keyVec_models (i : Fin k) : (f.keyVec i).Models (table f.angle i).v := by
  rw [keyVec,table_eq,table_eq]
  exact f.basisVec_models _

def mixVec (L : Span.Mix (Fin k)) :=
  Vec.collect (fun a : Fin k × ℕ => (f.keyVec a.1).mul a.2) L

theorem mixVec_models (p : Sine.Code k) :
    (f.mixVec p.main).Models (f.cacheNum p).v := by
  intro j
  rw [mixVec,Vec.collect_v,list_sum]
  simp only [Vec.v_mul,Int.cast_sum,Int.cast_mul,Int.cast_natCast,cacheNum,weighted_x,
    Span.mix,List.get_eq_getElem,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (p.main[i].2 : ℝ) * (((f.keyVec p.main[i].1).v j : ℤ) : ℝ) =
    2 * ((p.main[i].2 : ℝ) * ((table f.angle p.main[i].1).v j).x)
  rw [f.keyVec_models p.main[i].1 j]
  ring

open PForm Box

def directPay (i : Fin k) : PForm d k :=
  let s := table f.angle i
  if s.fixed then 0 else scale (low s.a s.b) (vsq _ _ (f.keyVec_models i)) + res i

@[simp] theorem directPay_source (i : Fin k) :
    (f.directPay i).source = BSpan.pay f.angle i := by
  by_cases hi : (f.angle i).fixed = true <;> simp [directPay,BSpan.pay,hi]

def directSine (i : Fin k) : PForm d k :=
  let s := table f.angle i
  scale (s.a.cos / s.a.sin) (vlin _ _ (f.keyVec_models i)) - table f.directPay i

@[simp] theorem directSine_source (i : Fin k) :
    (f.directSine i).source = BSpan.sine f.angle i := by
  simp [directSine,BSpan.sine]

def directRebate (i : Fin k) : PForm d k :=
  table f.directPay i - scale (exactRat (1/6)) (vsq _ _ (f.keyVec_models i))

@[simp] theorem directRebate_source (i : Fin k) :
    (f.directRebate i).source = BSpan.rebate f.angle i := by
  simp [directRebate,BSpan.rebate]

def directSplitCost (i j l : Fin k) : PForm d k :=
  let A := table f.angle
  scale ((A j).a/(A i).a) (table f.directRebate j) +
    scale ((A l).a/(A i).a) (table f.directRebate l) +
    scale (up (A i).a (A i).b) (vsq _ _ (f.keyVec_models i)) - table f.directPay i

@[simp] theorem directSplitCost_source (i j l : Fin k) :
    (f.directSplitCost i j l).source = BSpan.splitCost f.angle i j l := by
  simp [directSplitCost,BSpan.splitCost]

def directCharge (L : Span.Mix (Fin k)) (a : Box) : PForm d k :=
  total fun i : Fin L.length =>
    scale (exactRat L[i].2 * (table f.angle L[i].1).a / a) (table f.directRebate L[i].1)

@[simp] theorem directCharge_source (L : Span.Mix (Fin k)) (a : Box) :
    (f.directCharge L a).source = BSpan.charge f.angle L a := by
  simp [directCharge,BSpan.charge]

def directNumeratorCost (p : Sine.Code k) : PForm d k :=
  let h := f.cacheNum p
  f.directCharge h.main h.a - scale (cos h.a / sin h.a) (vlin _ _ (f.mixVec_models p)) +
    match h.back with
    | none => scale (up h.a h.b) (vsq _ _ (f.mixVec_models p))
    | some m => f.directCharge m (pi-h.a) + scale (exactRat (117/1000)) (vsq _ _ (f.mixVec_models p))

@[simp] theorem directNumeratorCost_source (p : Sine.Code k) :
    (f.directNumeratorCost p).source = BSpan.numeratorCost f.angle (f.num p) := by
  have he : f.cacheNum p = f.num p := by simp only [cacheNum,num,table_eq]
  unfold directNumeratorCost BSpan.numeratorCost
  simp only [← he]
  cases (f.cacheNum p).back <;> simp

def directPieceCost (i : Fin k) (p : Sine.Code k) : PForm d k :=
  let S := table f.directSine
  scale (exactRat 2) (S i) - S p.l - S p.r - S p.g + f.directNumeratorCost p

@[simp] theorem directPieceCost_source (i : Fin k) (p : Sine.Code k) :
    (f.directPieceCost i p).source = BSpan.pieceCost f.angle i (f.term p) := by
  simp [directPieceCost,BSpan.pieceCost,term]

def directArcCost (i : Fin k) (P : Fin n → Sine.Code k) (r : ℚ) : PForm d k :=
  let A := table f.angle
  let u := BSpan.quickSum A i (fun j => f.cacheTerm (P j))
  let R := 1+(exactRat r-1)*u
  const (log (exactRat 2 * BSpan.sn A i)) + table f.directSine i +
    if r = 0 then 0 else
      const (log ((1-u)/R) / exactRat 2) + total fun j =>
        scale ((exactRat r * BSpan.quickLoss A i (f.cacheTerm (P j))) / (exactRat 2*(1-u)))
          (const (log (exactRat r/R)) + f.directPieceCost i (P j))

@[simp] theorem directArcCost_source (i : Fin k) (P : Fin n → Sine.Code k) (r : ℚ) :
    (f.directArcCost i P r).source = BSpan.arcCost f.angle i (fun j => f.term (P j)) r := by
  unfold directArcCost BSpan.arcCost
  split <;> simp

def directCrossCost (i j : Fin k) (r : ℚ) : PForm d k :=
  let A := table f.angle
  let a := (A i).a
  let b := (A j).a
  let u := BSpan.quickCross A i j
  let R := 1+(exactRat r-1)*u
  let hv := (f.keyVec_models i).add (f.keyVec_models j)
  if r = 0 then 0 else
    const (log ((1-u)/R)/exactRat 2) + scale ((exactRat r*u)/(exactRat 2*(1-u)))
      (const (log (exactRat r/R)) - table f.directSine i - table f.directSine j +
        scale (sin (a+b)/cos (a+b)) (vlin _ _ hv) +
        scale (cosUp (a+b) (pi/exactRat 3)) (vsq _ _ hv))

@[simp] theorem directCrossCost_source (i j : Fin k) (r : ℚ) :
    (f.directCrossCost i j r).source = BSpan.crossCost f.angle i j r := by
  unfold directCrossCost BSpan.crossCost
  split <;> simp

def directRowForm (u : Row k) : PForm d k :=
  match u.method with
  | .arc _ _ m P =>
      f.directArcCost m (fun i : Fin P.length => P.get i) (price u)
  | .cross _ _ _ l r => f.directCrossCost l r (price u)
  | .trivial => 0

@[simp] theorem directRowForm_source (u : Row k) :
    (directRowForm f u).source = rowForm f u := by
  unfold directRowForm rowForm
  cases u.method <;> simp

def directBound (R : List (Row k)) (den : ℕ) : PForm d k :=
  PForm.total fun i : Fin R.length =>
    PForm.scale (Box.exactRat ((R.get i).w / (den:ℚ))) (f.directRowForm (R.get i))

@[simp] theorem directBound_source (R : List (Row k)) (den : ℕ) :
    (directBound f R den).source = bound f R den := by
  unfold directBound bound
  simp

def directBonusForm (b : Bonus k) : PForm d k :=
  match b.op with
  | .transfer i j l => f.directSplitCost i j l
  | .displace i j => BSpan.fastDisplace (table f.angle) i (f.moved i j)

@[simp] theorem directBonusForm_source (b : Bonus k) :
    (directBonusForm f b).source = bonusForm f b := by
  unfold directBonusForm bonusForm
  cases b.op <;> simp

def directAdded (B : List (Bonus k)) (den : ℕ) : PForm d k :=
  PForm.total fun i : Fin B.length =>
    PForm.scale (Box.exactRat ((B.get i).w/(den:ℚ))) (f.directBonusForm (B.get i))

@[simp] theorem directAdded_source (B : List (Bonus k)) (den : ℕ) :
    (directAdded f B den).source = added f B den := by
  unfold directAdded added
  simp

def directBasic (R : List (Row k)) (B : List (Bonus k)) (den : ℕ) :=
  f.directBound R den + f.directAdded B den

@[simp] theorem directBasic_source (R : List (Row k)) (B : List (Bonus k)) (den : ℕ) :
    (directBasic f R B den).source = basic f R B den := by
  unfold directBasic basic
  simp

def directBudget := f.directBasic l.R l.A l.den + f.packedPivotCost l

@[simp] theorem directBudget_source :
    (directBudget f l).source = budget f l := by
  unfold directBudget budget
  simp

@[simp] theorem direct_real : (f.directBudget l).asForm.real = (f.budget l).real := by
  rw [PForm.asForm_real,directBudget_source]

variable [NeZero n] {z : Fin n → ℂ} {τ : Type*} [Fintype τ]

theorem exclude_direct (p : Chart z) (hc : List.ofFn p.c = l.c) (hi : Function.Injective z)
    (hf : f.Fits p.t n) (ht : (f.t 0).x = 0) (hn : (f.t n).x = Real.pi)
    (h : f.verified l = true) {μ : ℚ} {Z : Option (Fin d) → τ → ℤ} {b t : ℕ}
    (hm : (f.directBudget l).asForm.losing_lower (boxLevel n μ) Z b t = true) :
    F p.slotsFn < level n μ := by
  have hv : f.Supports p l.c := ⟨hc,hf,verified_keys h,ht,hn⟩
  rw [← boxLevel_x]
  have hu := f.major l p hc hi hf ht hn h
  rw [eval,← f.direct_real] at hu
  exact hu.trans_lt (BForm.losing_lower_sound hm _ _ (Span.remainder_nonneg _ _ hv.valid))

end Frame

end Erdos1045.Sine
