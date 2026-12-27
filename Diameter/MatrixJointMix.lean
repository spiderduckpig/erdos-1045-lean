module

public import Diameter.MatrixJointIndex
public import Diameter.MatrixDirect
import Diameter.BuildAfterWordJointDefs

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint

/-- Integral coefficients of a linear combination of the displacement,
its opposite, and the repeated center field. -/
structure Mix where
  a : ℤ
  b : ℤ
  c : ℤ

namespace Mix

variable {m : ℕ} [NeZero m]

def weight (V : Mix) (t : Bool) : Index m → ℤ
  | .inl _ => if t then V.b else V.a
  | .inr (.inl _) => V.c
  | _ => 0

def target (t : Bool) : Index m → Coord (2*m)
  | .inl p => if t then (p.1 + Word.half m, p.2) else p
  | .inr (.inl p) =>
    if t then (Secant.slot p.1 + Word.half m, p.2) else (Secant.slot p.1, p.2)
  | _ => (0,false)

noncomputable section

def points (V : Mix) (y : Fin (2*m) → ℂ) (x : Fin m → ℂ) (i : Fin (2*m)) : ℂ :=
  V.a * y i + V.b * y (i + Word.half m) + V.c * x (Secant.halfIndex i)

def row (V : Mix) (u : Coord (2*m) → ℝ) (p : Index m) : ℝ :=
  V.weight false p * u (target false p) + V.weight true p * u (target true p)

def pull (V : Mix) (A : Mat (Coord (2*m))) (p q : Index m) : ℝ :=
  V.row (fun i => V.row (A i) q) p

variable (V : Mix) (y : Fin (2*m) → ℂ) (x : Fin m → ℂ) (g : ℂ) (s : Fin m → ℝ)

set_option maxHeartbeats 800000 in
theorem lin_row (u : Coord (2*m) → ℝ) :
    lin (V.row u) (vector y x g s) = lin u (coords (V.points y x)) := by
  simp only [lin, Fintype.sum_sum_type, Fintype.sum_prod_type, row, weight, target,
    Bool.false_eq_true, ↓reduceIte, vector, Int.cast_zero, zero_mul, add_zero,
    Finset.sum_const_zero]
  rw [Secant.sum_slot, Secant.sum_slot (m := m) (fun i => ∑ b : Bool,
    u (i,b) * coords (V.points y x) (i,b)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [points, Secant.halfIndex_opposite, Secant.halfIndex_slot,
    Word.add_half_twice, Complex.mul_re, Complex.mul_im]
  ring

theorem quad_pull (A : Mat (Coord (2*m))) :
    quad (V.pull A) (vector y x g s) = quad A (coords (V.points y x)) := by
  let w := vector y x g s
  let z := coords (V.points y x)
  have h (p : Index m) :
      lin (V.pull A p) w = V.row (fun i => lin (A i) z) p := by
    change lin (((V.weight false p : ℝ) • V.row (A (target false p))) +
      ((V.weight true p : ℝ) • V.row (A (target true p)))) w = _
    rw [lin_add, lin_smul, lin_smul, lin_row, lin_row]
    rfl
  have he {ι : Type} [Fintype ι] (B : Mat ι) (v : ι → ℝ) :
      quad B v = lin (fun i => lin (B i) v) v := by
    simp only [quad, lin, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change quad _ w = quad A z
  rw [he, he, funext h, lin_row]

theorem symm {A : Mat (Coord (2*m))} (h : Sym A) : Sym (V.pull A) := by
  intro p q
  simp only [pull, row]
  rw [h (target false q) (target false p), h (target true q) (target false p),
    h (target false q) (target true p), h (target true q) (target true p)]
  ring

end

open Fixed

def times (k : ℤ) (b : Ball) : Ball :=
  if k = 0 then 0 else ⟨k*b.c, |k| * b.r⟩

theorem times_holds {b : Ball} {s x : ℝ} (k : ℤ) (h : Holds b s x) :
    Holds (times k b) s (k*x) := by
  rw [times]
  split
  · next hk => rw [hk, Int.cast_zero, zero_mul]; exact zero _
  · simp only [Holds, Int.cast_mul, Int.cast_abs, mul_left_comm s (k : ℝ), ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

def rowFixed (V : Mix) (u : Coord (2*m) → Ball) (p : Index m) : Ball :=
  times (V.weight false p) (u (target false p)) + times (V.weight true p) (u (target true p))

def pullFixed (V : Mix) (A : FTable (Coord (2*m))) (p q : Index m) : Ball :=
  V.rowFixed (fun i => V.rowFixed (A i) q) p

theorem holds_row (V : Mix) {u : Coord (2*m) → Ball} {x : Coord (2*m) → ℝ}
    (h : ∀ p, Holds (u p) degreeThree (x p)) (p : Index m) :
    Holds (V.rowFixed u p) degreeThree (V.row x p) :=
  (times_holds _ (h _)).add (times_holds _ (h _))

theorem valid_pull (V : Mix) {F : FTable (Coord (2*m))} {A : Mat (Coord (2*m))}
    (h : Valid F A) : Valid (V.pullFixed F) (V.pull A) :=
  fun p q => V.holds_row (fun i => V.holds_row (h i) q) p

end Mix

end Erdos1045.SecantMatrix.Joint
