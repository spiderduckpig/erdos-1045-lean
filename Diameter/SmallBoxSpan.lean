module

public import Diameter.SmallBoxForm

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

namespace Box

def phi (a : Box) := a-1-log a

def psi (a b : Box) := log (sin a / sin b) + (b-a) * (cos a / sin a)

def chi (a b : Box) := log (cos a / cos b) - (b-a) * (sin a / cos a)

def quotient (a b z : Box) (t : ℝ) (h : b.x ≠ a.x → t = z.x / (b.x-a.x)^2) : Box :=
  let p := z / square (b-a)
  ⟨t,p.q,p.ok && decide (b.q.hi < a.q.lo ∨ a.q.hi < b.q.lo) && a.ok && b.ok,fun hp => by
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
    have ha := a.sound hp.1.2
    have hb := b.sound hp.2
    have hd : b.x ≠ a.x := hp.1.1.2.elim
      (fun hl => (hb.lt_of_hi_lt_lo ha hl).ne)
      (fun hl => (ha.lt_of_hi_lt_lo hb hl).ne')
    rw [h hd]
    exact p.sound hp.1.1.1⟩

def low (a b : Box) : Box :=
  quotient a b (psi a b) (L a.x b.x) fun h => by rw [L,ite_eq_right h]; rfl

def up (a b : Box) : Box :=
  quotient a b (psi a b - phi (b/a)) (U a.x b.x) fun h => by rw [U,ite_eq_right h]; rfl

def cosUp (a b : Box) : Box :=
  quotient a b (chi a b) (V a.x b.x) fun h => by rw [V,ite_eq_right h]; rfl

@[simp] theorem low_x (a b : Box) : (low a b).x = L a.x b.x := rfl
@[simp] theorem up_x (a b : Box) : (up a b).x = U a.x b.x := rfl
@[simp] theorem cosUp_x (a b : Box) : (cosUp a b).x = V a.x b.x := rfl
@[simp] theorem psi_x (a b : Box) : (psi a b).x = B a.x b.x := rfl

end Box

structure BSpan (d : ℕ) where
  a : Box
  b : Box
  v : Fin d → Box
  fixed : Bool

namespace BSpan

open Box BForm

variable {d k : ℕ} (A : Fin k → BSpan d)

def real (s : BSpan d) : Span (Fin d) := ⟨s.a.x,s.b.x,fun i => (s.v i).x,s.fixed⟩

def tab (i : Fin k) := (A i).real

def pay (i : Fin k) : BForm d k :=
  if (A i).fixed then 0 else scale (low (A i).a (A i).b) (sq (A i).v) + res i

def sine (i : Fin k) : BForm d k :=
  scale ((A i).a.cos / (A i).a.sin) (lin (A i).v) - pay A i

def rebate (i : Fin k) : BForm d k :=
  pay A i - scale (exactRat (1/6)) (sq (A i).v)

def splitCost (i j l : Fin k) : BForm d k :=
  scale ((A j).a/(A i).a) (rebate A j) + scale ((A l).a/(A i).a) (rebate A l) +
    scale (up (A i).a (A i).b) (sq (A i).v) - pay A i

def displace (i : Fin k) (p : Box) : BForm d k :=
  let s := A i
  let l := low p s.b
  const (psi p s.a - l * (s.a-p).square) +
    scale (p.cos / p.sin - s.a.cos / s.a.sin - exactRat 2*l*(s.a-p)) (lin s.v) -
    scale l (sq s.v) + pay A i

@[simp] theorem pay_real (i : Fin k) :
    (pay A i).real = Span.pay (tab A) i := by
  unfold pay Span.pay
  simp only [tab,real]
  by_cases h : (A i).fixed = true <;> simp [h]

@[simp] theorem sine_real (i : Fin k) :
    (sine A i).real = Span.sine (tab A) i := by
  simp [sine,Span.sine,tab,real]

@[simp] theorem rebate_real (i : Fin k) :
    (rebate A i).real = Span.rebate (tab A) i := by
  simp [rebate,Span.rebate,tab,real]

@[simp] theorem split_real (i j l : Fin k) :
    (splitCost A i j l).real = Span.splitCost (tab A) i j l := by
  simp [splitCost,Span.splitCost,tab,real]

@[simp] theorem displace_real (i : Fin k) (p : Box) :
    (displace A i p).real = Span.displace (tab A) i p.x := by
  simp [displace,Span.displace,tab,real]

end BSpan

end Erdos1045.Sine
