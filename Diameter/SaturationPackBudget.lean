module

public import Diameter.SaturationPackForm

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

variable {d k n : ℕ}

namespace BSpan

open PForm Box

variable (A : Fin k → BSpan d)

def packedPay (i : Fin k) : PForm d k :=
  if (A i).fixed then 0 else scale (low (A i).a (A i).b) (sq (A i).v) + res i

@[simp] theorem packedPay_source (i : Fin k) :
    (packedPay A i).source = pay A i := by
  unfold packedPay pay
  split <;> simp

def packedSine (i : Fin k) : PForm d k :=
  scale ((A i).a.cos / (A i).a.sin) (lin (A i).v) - packedPay A i

@[simp] theorem packedSine_source (i : Fin k) :
    (packedSine A i).source = sine A i := by
  unfold packedSine sine
  simp

def packedRebate (i : Fin k) : PForm d k :=
  packedPay A i - scale (exactRat (1/6)) (sq (A i).v)

@[simp] theorem packedRebate_source (i : Fin k) :
    (packedRebate A i).source = rebate A i := by
  unfold packedRebate rebate
  simp

def packedSplitCost (i j l : Fin k) : PForm d k :=
  scale ((A j).a/(A i).a) (packedRebate A j) + scale ((A l).a/(A i).a) (packedRebate A l) +
    scale (up (A i).a (A i).b) (sq (A i).v) - packedPay A i

@[simp] theorem packedSplitCost_source (i j l : Fin k) :
    (packedSplitCost A i j l).source = splitCost A i j l := by
  unfold packedSplitCost splitCost
  simp

def packedDisplace (i : Fin k) (p : Box) : PForm d k :=
  let s := A i
  let l := low p s.b
  const (psi p s.a - l * (s.a-p).square) +
    scale (p.cos / p.sin - s.a.cos / s.a.sin - exactRat 2*l*(s.a-p)) (lin s.v) -
    scale l (sq s.v) + packedPay A i

@[simp] theorem packedDisplace_source (i : Fin k) (p : Box) :
    (packedDisplace A i p).source = displace A i p := by
  unfold packedDisplace displace
  simp

def packedCharge (L : Span.Mix (Fin k)) (a : Box) : PForm d k :=
  total fun i : Fin L.length =>
    scale (exactRat L[i].2 * (A L[i].1).a / a) (packedRebate A L[i].1)

@[simp] theorem packedCharge_source (L : Span.Mix (Fin k)) (a : Box) :
    (packedCharge A L a).source = charge A L a := by
  unfold packedCharge charge
  simp

def packedNumeratorCost (h : BH d k) : PForm d k :=
  packedCharge A h.main h.a - scale (cos h.a / sin h.a) (lin h.v) +
    match h.back with
    | none => scale (up h.a h.b) (sq h.v)
    | some m => packedCharge A m (pi-h.a) + scale (exactRat (117/1000)) (sq h.v)

@[simp] theorem packedNumeratorCost_source (h : BH d k) :
    (packedNumeratorCost A h).source = numeratorCost A h := by
  unfold packedNumeratorCost numeratorCost
  cases h.back <;> simp

def packedPieceCost (i : Fin k) (p : BP d k) : PForm d k :=
  scale (exactRat 2) (packedSine A i) - packedSine A p.left - packedSine A p.right - packedSine A p.gap +
    packedNumeratorCost A p.H

@[simp] theorem packedPieceCost_source (i : Fin k) (p : BP d k) :
    (packedPieceCost A i p).source = pieceCost A i p := by
  unfold packedPieceCost pieceCost
  simp

def packedArcCost (i : Fin k) (P : Fin n → BP d k) (r : ℚ) : PForm d k :=
  let u := tLoss A i P
  let R := 1+(exactRat r-1)*u
  const (log (exactRat 2 * sin (A i).a)) + packedSine A i +
    if r = 0 then 0 else
      const (log ((1-u)/R) / exactRat 2) + total fun j =>
        scale ((exactRat r * refLoss A i (P j)) / (exactRat 2*(1-u)))
          (const (log (exactRat r/R)) + packedPieceCost A i (P j))

@[simp] theorem packedArcCost_source (i : Fin k) (P : Fin n → BP d k) (r : ℚ) :
    (packedArcCost A i P r).source = arcCost A i P r := by
  unfold packedArcCost arcCost
  split <;> simp

def packedCrossCost (i j : Fin k) (r : ℚ) : PForm d k :=
  let a := (A i).a
  let b := (A j).a
  let u := crossT A i j
  let R := 1+(exactRat r-1)*u
  let v := fun l => (A i).v l + (A j).v l
  if r = 0 then 0 else
    const (log ((1-u)/R)/exactRat 2) + scale ((exactRat r*u)/(exactRat 2*(1-u)))
      (const (log (exactRat r/R)) - packedSine A i - packedSine A j +
        scale (sin (a+b)/cos (a+b)) (lin v) +
        scale (cosUp (a+b) (pi/exactRat 3)) (sq v))

@[simp] theorem packedCrossCost_source (i j : Fin k) (r : ℚ) :
    (packedCrossCost A i j r).source = crossCost A i j r := by
  unfold packedCrossCost crossCost
  split <;> simp

end BSpan

namespace Frame

variable (f : Frame d k) (l : Plan k)

def packedRowForm (u : Row k) : PForm d k :=
  match u.method with
  | .arc _ _ m P =>
      BSpan.packedArcCost f.angle m (fun i : Fin P.length => f.term (P.get i)) (price u)
  | .cross _ _ _ l r => BSpan.packedCrossCost f.angle l r (price u)
  | .trivial => 0

@[simp] theorem packedRowForm_source (u : Row k) :
    (packedRowForm f u).source = rowForm f u := by
  unfold packedRowForm rowForm
  cases u.method <;> simp

def packedBound (R : List (Row k)) (den : ℕ) : PForm d k :=
  PForm.total fun i : Fin R.length =>
    PForm.scale (Box.exactRat ((R.get i).w / (den:ℚ))) (f.packedRowForm (R.get i))

@[simp] theorem packedBound_source (R : List (Row k)) (den : ℕ) :
    (packedBound f R den).source = bound f R den := by
  unfold packedBound bound
  simp

def packedBonusForm (b : Bonus k) : PForm d k :=
  match b.op with
  | .transfer i j l => BSpan.packedSplitCost f.angle i j l
  | .displace i j => BSpan.packedDisplace f.angle i (f.moved i j)

@[simp] theorem packedBonusForm_source (b : Bonus k) :
    (packedBonusForm f b).source = bonusForm f b := by
  unfold packedBonusForm bonusForm
  cases b.op <;> simp

def packedAdded (B : List (Bonus k)) (den : ℕ) : PForm d k :=
  PForm.total fun i : Fin B.length =>
    PForm.scale (Box.exactRat ((B.get i).w/(den:ℚ))) (f.packedBonusForm (B.get i))

@[simp] theorem packedAdded_source (B : List (Bonus k)) (den : ℕ) :
    (packedAdded f B den).source = added f B den := by
  unfold packedAdded added
  simp

def packedBasic (R : List (Row k)) (B : List (Bonus k)) (den : ℕ) :=
  f.packedBound R den + f.packedAdded B den

@[simp] theorem packedBasic_source (R : List (Row k)) (B : List (Bonus k)) (den : ℕ) :
    (packedBasic f R B den).source = basic f R B den := by
  unfold packedBasic basic
  simp

def packedPivotTerm (c : List ℕ) (j a i : ℕ) : PForm d k :=
  let x := f.pivotReal c a i
  let y := f.pivotImag c a i
  let v := f.pivotRow c j i
  PForm.const x - PForm.scale y (PForm.lin v) +
    PForm.scale (pivotE x y (f.pivotRadius c j i)) (PForm.sq v)

@[simp] theorem packedPivotTerm_source (c : List ℕ) (j a i : ℕ) :
    (packedPivotTerm f c j a i).source = pivotTerm f c j a i := by
  unfold packedPivotTerm pivotTerm
  simp

def packedPivotForm (c : List ℕ) (j a : ℕ) : PForm d k :=
  PForm.total (fun i : Fin c.length => f.packedPivotTerm c j a i.val)

@[simp] theorem packedPivotForm_source (c : List ℕ) (j a : ℕ) :
    (packedPivotForm f c j a).source = pivotForm f c j a := by
  unfold packedPivotForm pivotForm
  simp

def packedPivotCost : PForm d k :=
  PForm.total fun i : Fin l.C.length =>
    let p := l.C.get i
    PForm.scale (Box.exactRat (p.w/(l.den:ℚ))) (f.packedPivotForm l.c p.j p.a)

@[simp] theorem packedPivotCost_source :
    (packedPivotCost f l).source = pivotCost f l := by
  unfold packedPivotCost pivotCost
  simp

def packedBudget := f.packedBasic l.R l.A l.den + f.packedPivotCost l

@[simp] theorem packedBudget_source :
    (packedBudget f l).source = budget f l := by
  unfold packedBudget budget
  simp

@[simp] theorem packed_real : (f.packedBudget l).asForm.real = (f.budget l).real := by
  rw [PForm.asForm_real,packedBudget_source]

variable [NeZero n] {z : Fin n → ℂ} {τ : Type*} [Fintype τ]

theorem exclude_packed (p : Chart z) (hc : List.ofFn p.c = l.c) (hi : Function.Injective z)
    (hf : f.Fits p.t n) (ht : (f.t 0).x = 0) (hn : (f.t n).x = Real.pi)
    (h : f.verified l = true) {μ : ℚ} {Z : Option (Fin d) → τ → ℤ} {b t : ℕ}
    (hm : (f.packedBudget l).asForm.losing_lower (boxLevel n μ) Z b t = true) :
    F p.slotsFn < level n μ := by
  have hv : f.Supports p l.c := ⟨hc,hf,verified_keys h,ht,hn⟩
  rw [← boxLevel_x]
  have hu := f.major l p hc hi hf ht hn h
  rw [eval,← f.packed_real] at hu
  exact hu.trans_lt (BForm.losing_lower_sound hm _ _ (Span.remainder_nonneg _ _ hv.valid))

end Frame

end Erdos1045.Sine
