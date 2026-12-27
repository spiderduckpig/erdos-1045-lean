module

public import Diameter.SaturationPackBudget

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

variable {d k n : ℕ}

/-- Materialize the finite table before repeated lookups. This keeps a common
expression for the values of the same key at distinct syntax locations. -/
def table {α : Type*} (f : Fin k → α) (i : Fin k) : α :=
  (List.ofFn f)[i.val]'(by simp)

@[simp] theorem table_eq {α : Type*} (f : Fin k → α) : table f = f := by
  funext i
  simp [table]

namespace BSpan

open PForm Box

variable (A : Fin k → BSpan d)

def sn (i : Fin k) : Box := table (fun j => sin (A j).a) i

def quickLoss (i : Fin k) (p : BP d k) :=
  exactRat 4 * sn A p.left * sn A p.right * sn A p.gap * sin p.H.a /
    (sn A i).square

def quickSum (i : Fin k) (P : Fin n → BP d k) := Box.sum fun j => quickLoss A i (P j)

def quickCross (i j : Fin k) : Box :=
  (exactRat 8 * sn A i * sn A j * cos ((A i).a+(A j).a)).trim

@[simp] theorem sn_eq (i : Fin k) : sn A i = sin (A i).a := by rw [sn,table_eq]
@[simp] theorem quickLoss_eq (i : Fin k) (p : BP d k) :
    quickLoss A i p = refLoss A i p := by simp only [quickLoss,refLoss,sn_eq]
@[simp] theorem quickSum_eq (i : Fin k) (P : Fin n → BP d k) :
    quickSum A i P = tLoss A i P := by simp only [quickSum,tLoss,quickLoss_eq]
@[simp] theorem quickCross_eq (i j : Fin k) :
    quickCross A i j = crossT A i j := by simp only [quickCross,crossT,sn_eq]

def fastPay (i : Fin k) : PForm d k :=
  if (A i).fixed then 0 else scale (low (A i).a (A i).b) (sq (A i).v) + res i

@[simp] theorem fastPay_source (i : Fin k) :
    (fastPay A i).source = pay A i := by
  unfold fastPay pay
  split <;> simp

def fastSine (i : Fin k) : PForm d k :=
  scale ((A i).a.cos / (A i).a.sin) (lin (A i).v) - table (fastPay A) i

@[simp] theorem fastSine_source (i : Fin k) :
    (fastSine A i).source = sine A i := by
  unfold fastSine sine
  simp

def fastRebate (i : Fin k) : PForm d k :=
  table (fastPay A) i - scale (exactRat (1/6)) (sq (A i).v)

@[simp] theorem fastRebate_source (i : Fin k) :
    (fastRebate A i).source = rebate A i := by
  unfold fastRebate rebate
  simp

def fastSplitCost (i j l : Fin k) : PForm d k :=
  scale ((A j).a/(A i).a) (table (fastRebate A) j) + scale ((A l).a/(A i).a) (table (fastRebate A) l) +
    scale (up (A i).a (A i).b) (sq (A i).v) - table (fastPay A) i

@[simp] theorem fastSplitCost_source (i j l : Fin k) :
    (fastSplitCost A i j l).source = splitCost A i j l := by
  unfold fastSplitCost splitCost
  simp

def fastDisplace (i : Fin k) (p : Box) : PForm d k :=
  let s := A i
  let l := low p s.b
  const (psi p s.a - l * (s.a-p).square) +
    scale (p.cos / p.sin - s.a.cos / s.a.sin - exactRat 2*l*(s.a-p)) (lin s.v) -
    scale l (sq s.v) + table (fastPay A) i

@[simp] theorem fastDisplace_source (i : Fin k) (p : Box) :
    (fastDisplace A i p).source = displace A i p := by
  unfold fastDisplace displace
  simp

def fastCharge (L : Span.Mix (Fin k)) (a : Box) : PForm d k :=
  total fun i : Fin L.length =>
    scale (exactRat L[i].2 * (A L[i].1).a / a) (table (fastRebate A) L[i].1)

@[simp] theorem fastCharge_source (L : Span.Mix (Fin k)) (a : Box) :
    (fastCharge A L a).source = charge A L a := by
  unfold fastCharge charge
  simp

def fastNumeratorCost (h : BH d k) : PForm d k :=
  fastCharge A h.main h.a - scale (cos h.a / sin h.a) (lin h.v) +
    match h.back with
    | none => scale (up h.a h.b) (sq h.v)
    | some m => fastCharge A m (pi-h.a) + scale (exactRat (117/1000)) (sq h.v)

@[simp] theorem fastNumeratorCost_source (h : BH d k) :
    (fastNumeratorCost A h).source = numeratorCost A h := by
  unfold fastNumeratorCost numeratorCost
  cases h.back <;> simp

def fastPieceCost (i : Fin k) (p : BP d k) : PForm d k :=
  scale (exactRat 2) (table (fastSine A) i) - table (fastSine A) p.left - table (fastSine A) p.right - table (fastSine A) p.gap +
    fastNumeratorCost A p.H

@[simp] theorem fastPieceCost_source (i : Fin k) (p : BP d k) :
    (fastPieceCost A i p).source = pieceCost A i p := by
  unfold fastPieceCost pieceCost
  simp

def fastArcCost (i : Fin k) (P : Fin n → BP d k) (r : ℚ) : PForm d k :=
  let u := quickSum A i P
  let R := 1+(exactRat r-1)*u
  const (log (exactRat 2 * sn A i)) + table (fastSine A) i +
    if r = 0 then 0 else
      const (log ((1-u)/R) / exactRat 2) + total fun j =>
        scale ((exactRat r * quickLoss A i (P j)) / (exactRat 2*(1-u)))
          (const (log (exactRat r/R)) + fastPieceCost A i (P j))

@[simp] theorem fastArcCost_source (i : Fin k) (P : Fin n → BP d k) (r : ℚ) :
    (fastArcCost A i P r).source = arcCost A i P r := by
  unfold fastArcCost arcCost
  split <;> simp

def fastCrossCost (i j : Fin k) (r : ℚ) : PForm d k :=
  let a := (A i).a
  let b := (A j).a
  let u := quickCross A i j
  let R := 1+(exactRat r-1)*u
  let v := fun l => (A i).v l + (A j).v l
  if r = 0 then 0 else
    const (log ((1-u)/R)/exactRat 2) + scale ((exactRat r*u)/(exactRat 2*(1-u)))
      (const (log (exactRat r/R)) - table (fastSine A) i - table (fastSine A) j +
        scale (sin (a+b)/cos (a+b)) (lin v) +
        scale (cosUp (a+b) (pi/exactRat 3)) (sq v))

@[simp] theorem fastCrossCost_source (i j : Fin k) (r : ℚ) :
    (fastCrossCost A i j r).source = crossCost A i j r := by
  unfold fastCrossCost crossCost
  split <;> simp

end BSpan

namespace Frame

variable (f : Frame d k) (l : Plan k)

def cacheNum (p : Code k) : BH d k :=
  let A := table f.angle
  ⟨weighted p.main (fun i => (A i).a),Box.pi * Box.exactRat p.m / Box.exactRat 6,
    fun j => weighted p.main (fun i => (A i).v j),
    p.main,if p.m < 6 then none else some p.back⟩

def cacheTerm (p : Code k) : BP d k := ⟨p.l,p.r,p.g,f.cacheNum p⟩

@[simp] theorem cacheTerm_eq (p : Code k) :
    f.cacheTerm p = f.term p := by simp only [cacheTerm,cacheNum,table_eq,term,num]

def fastRowForm (u : Row k) : PForm d k :=
  match u.method with
  | .arc _ _ m P =>
      BSpan.fastArcCost (table f.angle) m (fun i : Fin P.length => f.cacheTerm (P.get i)) (price u)
  | .cross _ _ _ l r => BSpan.fastCrossCost (table f.angle) l r (price u)
  | .trivial => 0

@[simp] theorem fastRowForm_source (u : Row k) :
    (fastRowForm f u).source = rowForm f u := by
  unfold fastRowForm rowForm
  cases u.method <;> simp

def fastBound (R : List (Row k)) (den : ℕ) : PForm d k :=
  PForm.total fun i : Fin R.length =>
    PForm.scale (Box.exactRat ((R.get i).w / (den:ℚ))) (f.fastRowForm (R.get i))

@[simp] theorem fastBound_source (R : List (Row k)) (den : ℕ) :
    (fastBound f R den).source = bound f R den := by
  unfold fastBound bound
  simp

def fastBonusForm (b : Bonus k) : PForm d k :=
  match b.op with
  | .transfer i j l => BSpan.fastSplitCost (table f.angle) i j l
  | .displace i j => BSpan.fastDisplace (table f.angle) i (f.moved i j)

@[simp] theorem fastBonusForm_source (b : Bonus k) :
    (fastBonusForm f b).source = bonusForm f b := by
  unfold fastBonusForm bonusForm
  cases b.op <;> simp

def fastAdded (B : List (Bonus k)) (den : ℕ) : PForm d k :=
  PForm.total fun i : Fin B.length =>
    PForm.scale (Box.exactRat ((B.get i).w/(den:ℚ))) (f.fastBonusForm (B.get i))

@[simp] theorem fastAdded_source (B : List (Bonus k)) (den : ℕ) :
    (fastAdded f B den).source = added f B den := by
  unfold fastAdded added
  simp

def fastBasic (R : List (Row k)) (B : List (Bonus k)) (den : ℕ) :=
  f.fastBound R den + f.fastAdded B den

@[simp] theorem fastBasic_source (R : List (Row k)) (B : List (Bonus k)) (den : ℕ) :
    (fastBasic f R B den).source = basic f R B den := by
  unfold fastBasic basic
  simp

def fastBudget := f.fastBasic l.R l.A l.den + f.packedPivotCost l

@[simp] theorem fastBudget_source :
    (fastBudget f l).source = budget f l := by
  unfold fastBudget budget
  simp

@[simp] theorem fast_real : (f.fastBudget l).asForm.real = (f.budget l).real := by
  rw [PForm.asForm_real,fastBudget_source]

variable [NeZero n] {z : Fin n → ℂ} {τ : Type*} [Fintype τ]

theorem exclude_fast (p : Chart z) (hc : List.ofFn p.c = l.c) (hi : Function.Injective z)
    (hf : f.Fits p.t n) (ht : (f.t 0).x = 0) (hn : (f.t n).x = Real.pi)
    (h : f.verified l = true) {μ : ℚ} {Z : Option (Fin d) → τ → ℤ} {b t : ℕ}
    (hm : (f.fastBudget l).asForm.losing_lower (boxLevel n μ) Z b t = true) :
    F p.slotsFn < level n μ := by
  have hv : f.Supports p l.c := ⟨hc,hf,verified_keys h,ht,hn⟩
  rw [← boxLevel_x]
  have hu := f.major l p hc hi hf ht hn h
  rw [eval,← f.fast_real] at hu
  exact hu.trans_lt (BForm.losing_lower_sound hm _ _ (Span.remainder_nonneg _ _ hv.valid))

end Frame

end Erdos1045.Sine
