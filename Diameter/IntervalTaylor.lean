module

public import Diameter.Defs
public import Diameter.Interval
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos1045.QI.Taylor

open Finset

/-- Integer numerators for the partial exponential sum and next power.
The sum has denominator d^n n! after n steps. -/
structure Acc where
  sr : ℤ
  si : ℤ
  pr : ℤ
  pi : ℤ
  den : ℕ
  deriving Repr

def step (z : Acc) (r i : ℤ) (m : ℕ) : Acc :=
  ⟨m * (z.sr + z.pr), m * (z.si + z.pi),
   z.pr * r - z.pi * i, z.pr * i + z.pi * r, m * z.den⟩

def run (r i : ℤ) (d : ℕ) : ℕ → Acc
  | 0 => ⟨0, 0, 1, 0, 1⟩
  | n+1 => step (run r i d n) r i ((n+1) * d)

def Acc.real (z : Acc) : ℚ := (z.sr : ℚ) / z.den

def Acc.imag (z : Acc) : ℚ := (z.si : ℚ) / z.den

noncomputable def embed (x y : ℤ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

noncomputable def Acc.sumC (z : Acc) : ℂ := embed z.sr z.si

noncomputable def Acc.powerC (z : Acc) : ℂ := embed z.pr z.pi

theorem step_sum (z : Acc) (r i : ℤ) (m : ℕ) :
    (step z r i m).sumC = (m : ℂ) * (z.sumC + z.powerC) := by
  simp only [step, Acc.sumC, Acc.powerC, embed, Int.cast_mul, Int.cast_add, Int.cast_natCast]
  ring

theorem step_power (z : Acc) (r i : ℤ) (m : ℕ) :
    (step z r i m).powerC = z.powerC * embed r i := by
  apply Complex.ext <;>
    simp [step, Acc.powerC, embed, Complex.mul_re, Complex.mul_im]

theorem den_eq (r i : ℤ) (d n : ℕ) : (run r i d n).den = d ^ n * n.factorial := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    change ((n+1) * d) * (run r i d n).den = _
    rw [ih, Nat.factorial_succ, pow_succ]
    ring

theorem power_eq (r i : ℤ) (d n : ℕ) : (run r i d n).powerC = embed r i ^ n := by
  induction n with
  | zero => simp [run, Acc.powerC, embed]
  | succ n ih => rw [run, step_power, ih, pow_succ]

theorem sum_eq (r i : ℤ) (d n : ℕ) (hd : 0 < d) :
    (run r i d n).sumC = ((run r i d n).den : ℂ) *
      ∑ j ∈ range n, (embed r i / d) ^ j / j.factorial := by
  induction n with
  | zero => simp [run, Acc.sumC, embed]
  | succ n ih =>
    have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
    have hterm : ((run r i d n).den : ℂ) * ((embed r i / d) ^ n / n.factorial) =
        embed r i ^ n := by
      rw [den_eq, Nat.cast_mul, Nat.cast_pow, div_pow]
      field_simp
    rw [run, step_sum, ih, power_eq, sum_range_succ]
    change _ = (↑(((n+1) * d) * (run r i d n).den) : ℂ) * _
    conv_rhs => rw [Nat.cast_mul, mul_assoc, mul_add, hterm]

theorem values (r i : ℤ) (d n : ℕ) (hd : 0 < d) :
    let z := run r i d n
    let s := ∑ j ∈ range n, (embed r i / d) ^ j / j.factorial
    (z.real : ℝ) = s.re ∧ (z.imag : ℝ) = s.im := by
  have hp : (run r i d n).den ≠ 0 := by
    rw [den_eq]
    exact mul_ne_zero (pow_ne_zero _ hd.ne') (Nat.factorial_pos _).ne'
  have heq : (run r i d n).sumC / (run r i d n).den =
      ∑ j ∈ range n, (embed r i / d) ^ j / j.factorial := by
    rw [sum_eq _ _ _ _ hd, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp)]
  dsimp only
  rw [← heq]
  simp [Acc.real, Acc.imag, Acc.sumC, embed]

end Erdos1045.QI.Taylor
