module

public import Diameter.SmallBoxSpan

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open BForm Box

structure BH (d k : ℕ) where
  a : Box
  b : Box
  v : Fin d → Box
  main : Span.Mix (Fin k)
  back : Option (Span.Mix (Fin k))

structure BP (d k : ℕ) where
  left : Fin k
  right : Fin k
  gap : Fin k
  H : BH d k

variable {d k n : ℕ}

def BH.real (h : BH d k) : Span.Numerator (Fin d) (Fin k) :=
  ⟨h.a.x,h.b.x,fun j => (h.v j).x,h.main,h.back⟩

def BP.real (p : BP d k) : Span.Piece (Fin d) (Fin k) :=
  ⟨p.left,p.right,p.gap,p.H.real⟩

namespace BSpan

variable (A : Fin k → BSpan d)

def charge (L : Span.Mix (Fin k)) (a : Box) : BForm d k :=
  total fun i : Fin L.length =>
    scale (exactRat L[i].2 * (A L[i].1).a / a) (rebate A L[i].1)

def numeratorCost (h : BH d k) : BForm d k :=
  charge A h.main h.a - scale (cos h.a / sin h.a) (lin h.v) +
    match h.back with
    | none => scale (up h.a h.b) (sq h.v)
    | some m => charge A m (pi-h.a) + scale (exactRat (117/1000)) (sq h.v)

def refLoss (i : Fin k) (p : BP d k) :=
  exactRat 4 * sin (A p.left).a * sin (A p.right).a * sin (A p.gap).a * sin p.H.a /
    (sin (A i).a).square

def pieceCost (i : Fin k) (p : BP d k) : BForm d k :=
  scale (exactRat 2) (sine A i) - sine A p.left - sine A p.right - sine A p.gap +
    numeratorCost A p.H

def tLoss (i : Fin k) (P : Fin n → BP d k) := Box.sum fun j => refLoss A i (P j)

def arcCost (i : Fin k) (P : Fin n → BP d k) (r : ℚ) : BForm d k :=
  let u := tLoss A i P
  let R := 1+(exactRat r-1)*u
  const (log (exactRat 2 * sin (A i).a)) + sine A i +
    if r = 0 then 0 else
      const (log ((1-u)/R) / exactRat 2) + total fun j =>
        scale ((exactRat r * refLoss A i (P j)) / (exactRat 2*(1-u)))
          (const (log (exactRat r/R)) + pieceCost A i (P j))

def crossT (i j : Fin k) : Box :=
  let a := (A i).a
  let b := (A j).a
  (exactRat 8 * sin a * sin b * cos (a+b)).trim

def crossCost (i j : Fin k) (r : ℚ) : BForm d k :=
  let a := (A i).a
  let b := (A j).a
  let u := crossT A i j
  let R := 1+(exactRat r-1)*u
  let v := fun l => (A i).v l + (A j).v l
  if r = 0 then 0 else
    const (log ((1-u)/R)/exactRat 2) + scale ((exactRat r*u)/(exactRat 2*(1-u)))
      (const (log (exactRat r/R)) - sine A i - sine A j +
        scale (sin (a+b)/cos (a+b)) (lin v) +
        scale (cosUp (a+b) (pi/exactRat 3)) (sq v))

@[simp] theorem charge_real (L : Span.Mix (Fin k)) (a : Box) :
    (charge A L a).real = Span.charge (tab A) L a.x := by
  simp [charge,Span.charge,tab,real]

@[simp] theorem numerator_real (h : BH d k) :
    (numeratorCost A h).real = Span.numeratorCost (tab A) h.real := by
  cases hb : h.back <;> simp [numeratorCost,Span.numeratorCost,BH.real,hb]

@[simp] theorem refLoss_x (i : Fin k) (p : BP d k) :
    (refLoss A i p).x = Span.refLoss (tab A) i p.real := by
  simp [refLoss,Span.refLoss,Span.Piece.value,loss,tab,real,BP.real,BH.real]

@[simp] theorem piece_real (i : Fin k) (p : BP d k) :
    (pieceCost A i p).real = Span.pieceCost (tab A) i p.real := by
  simp [pieceCost,Span.pieceCost,BP.real]

@[simp] theorem tLoss_x (i : Fin k) (P : Fin n → BP d k) :
    (tLoss A i P).x = ∑ j, Span.refLoss (tab A) i (P j).real := by simp [tLoss]

@[simp] theorem arc_real (i : Fin k) (P : Fin n → BP d k) (r : ℚ) :
    (arcCost A i P r).real = Span.arcCost (tab A) i (fun j => (P j).real) r := by
  by_cases hr : r = 0
  · subst r
    simp [arcCost,Span.arcCost,tab,real]
  · have hn : (r:ℝ) ≠ 0 := by exact_mod_cast hr
    simp [arcCost,Span.arcCost,radius,cost,hr,hn,tab,real]

@[simp] theorem crossT_x (i j : Fin k) :
    (crossT A i j).x = three ((tab A i).a) ((tab A j).a) := by
  simp [crossT,three,tab,real]

@[simp] theorem cross_real (i j : Fin k) (r : ℚ) :
    (crossCost A i j r).real = Span.crossCost (tab A) i j r := by
  by_cases hr : r = 0
  · subst r
    simp [crossCost,Span.crossCost]
  · have hn : (r:ℝ) ≠ 0 := by exact_mod_cast hr
    simp [crossCost,Span.crossCost,radius,cost,hr,hn,tab,real]

end BSpan

end Erdos1045.Sine
