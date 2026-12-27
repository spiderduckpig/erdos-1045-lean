module

public import Diameter.IntervalComplex
public import Diameter.IntervalLog
public import Diameter.IntervalFinite
public import Diameter.SmallArcForm

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset

/-- A real expression with a computable enclosure and an explicit validity test. -/
structure Box where
  x : ℝ
  q : QI
  ok : Bool
  sound : ok = true → q.Holds x

namespace Box

def exactRat (r : ℚ) : Box := ⟨r,QI.point r,true,fun _ => QI.holds_point r⟩

instance : Zero Box := ⟨⟨0,QI.point 0,true,fun _ => by simpa using QI.holds_point 0⟩⟩
instance : One Box := ⟨⟨1,QI.point 1,true,fun _ => by simpa using QI.holds_point 1⟩⟩

def pi : Box := ⟨Real.pi,QI.pi,true,fun _ => QI.holds_pi⟩

def trim (a : Box) : Box :=
  ⟨a.x,a.q.round (10^20),a.ok,fun h => (a.sound h).round _ (by decide)⟩

instance : Add Box := ⟨fun a b =>
  ⟨a.x+b.x,a.q+b.q,a.ok && b.ok,fun h =>
    (a.sound (Bool.and_eq_true _ _ |>.mp h).1).add (b.sound (Bool.and_eq_true _ _ |>.mp h).2)⟩⟩

instance : Sub Box := ⟨fun a b =>
  ⟨a.x-b.x,a.q-b.q,a.ok && b.ok,fun h =>
    (a.sound (Bool.and_eq_true _ _ |>.mp h).1).sub (b.sound (Bool.and_eq_true _ _ |>.mp h).2)⟩⟩

instance : Mul Box := ⟨fun a b =>
  ⟨a.x*b.x,a.q*b.q,a.ok && b.ok,fun h =>
    (a.sound (Bool.and_eq_true _ _ |>.mp h).1).mul (b.sound (Bool.and_eq_true _ _ |>.mp h).2)⟩⟩

instance : Neg Box := ⟨fun a => ⟨-a.x,-a.q,a.ok,fun h => (a.sound h).neg⟩⟩

instance : Div Box := ⟨fun a b =>
  trim ⟨a.x/b.x,a.q/b.q,a.ok && b.ok && decide b.q.Away,fun h => by
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact (a.sound h.1.1).div (b.sound h.1.2) h.2⟩⟩

def square (a : Box) : Box := ⟨a.x^2,a.q.sq,a.ok,fun h => (a.sound h).sq⟩

def max (a b : Box) : Box :=
  ⟨Max.max a.x b.x,a.q.upper b.q,a.ok && b.ok,fun h =>
    (a.sound (Bool.and_eq_true _ _ |>.mp h).1).max (b.sound (Bool.and_eq_true _ _ |>.mp h).2)⟩

def min (a b : Box) : Box :=
  ⟨Min.min a.x b.x,a.q.lower b.q,a.ok && b.ok,fun h =>
    (a.sound (Bool.and_eq_true _ _ |>.mp h).1).min (b.sound (Bool.and_eq_true _ _ |>.mp h).2)⟩

def abs (a : Box) : Box := ⟨|a.x|,a.q.abs,a.ok,fun h => (a.sound h).abs⟩

def sin (a : Box) : Box :=
  trim ⟨Real.sin a.x,(trim a).q.sin 38,a.ok,fun h => ((trim a).sound h).sin _⟩

def cos (a : Box) : Box :=
  trim ⟨Real.cos a.x,(trim a).q.cos 38,a.ok,fun h => ((trim a).sound h).cos _⟩

def log (a : Box) : Box :=
  trim ⟨Real.log a.x,(trim a).q.log 24,a.ok && decide (0 < (trim a).q.lo),fun h => by
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ((trim a).sound h.1).log _ h.2⟩

def sum {n : ℕ} (f : Fin n → Box) : Box :=
  ⟨∑ i, (f i).x, QI.sumN (fun i => if hi : i < n then (f ⟨i,hi⟩).q else QI.point 0) n,
    decide (∀ i, (f i).ok = true), fun h => by
      apply QI.holds_sumN
      intro i
      simpa only [dite_eq_left i.isLt] using (f i).sound ((of_decide_eq_true h) i)⟩

def lt (a b : Box) := a.ok && b.ok && decide (a.q.hi < b.q.lo)
def le (a b : Box) := a.ok && b.ok && decide (a.q.hi ≤ b.q.lo)
def hi (a : Box) (r : ℚ) := a.ok && decide (a.q.hi ≤ r)

theorem lt_sound {a b : Box} (h : lt a b = true) : a.x < b.x := by
  simp only [lt,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (a.sound h.1.1).lt_of_hi_lt_lo (b.sound h.1.2) h.2

theorem le_sound {a b : Box} (h : le a b = true) : a.x ≤ b.x := by
  simp only [le,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (a.sound h.1.1).le_of_hi_le_lo (b.sound h.1.2) h.2

theorem hi_sound {a : Box} {r : ℚ} (h : hi a r = true) : a.x ≤ r := by
  simp only [hi,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (a.sound h.1).le_of_hi_le_lo (QI.holds_point r) h.2

@[simp] theorem zero_x : (0:Box).x = 0 := rfl
@[simp] theorem one_x : (1:Box).x = 1 := rfl
@[simp] theorem rat_x (a : ℚ) : (exactRat a).x = a := rfl
@[simp] theorem pi_x : pi.x = Real.pi := rfl
@[simp] theorem trim_x (a : Box) : a.trim.x = a.x := rfl
@[simp] theorem add_x (a b : Box) : (a+b).x = a.x+b.x := rfl
@[simp] theorem sub_x (a b : Box) : (a-b).x = a.x-b.x := rfl
@[simp] theorem mul_x (a b : Box) : (a*b).x = a.x*b.x := rfl
@[simp] theorem div_x (a b : Box) : (a/b).x = a.x/b.x := rfl
@[simp] theorem neg_x (a : Box) : (-a).x = -a.x := rfl
@[simp] theorem square_x (a : Box) : a.square.x = a.x^2 := rfl
@[simp] theorem min_x (a b : Box) : (a.min b).x = Min.min a.x b.x := rfl
@[simp] theorem max_x (a b : Box) : (a.max b).x = Max.max a.x b.x := rfl
@[simp] theorem abs_x (a : Box) : a.abs.x = |a.x| := rfl
@[simp] theorem sin_x (a : Box) : a.sin.x = Real.sin a.x := rfl
@[simp] theorem cos_x (a : Box) : a.cos.x = Real.cos a.x := rfl
@[simp] theorem log_x (a : Box) : a.log.x = Real.log a.x := rfl
@[simp] theorem sum_x {n : ℕ} (f : Fin n → Box) : (sum f).x = ∑ i, (f i).x := rfl

end Box

end Erdos1045.Sine
