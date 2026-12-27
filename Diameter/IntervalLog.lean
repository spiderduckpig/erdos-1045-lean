module

public import Diameter.Defs
public import Diameter.Interval
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterMatrixCheck

@[expose] public section

namespace Erdos1045.QI

namespace Logarithm

/-- Product of the first n odd positive integers. -/
def oddProd : ℕ → ℕ
  | 0 => 1
  | n+1 => oddProd n * (2*n+1)

/-- Accumulate the first n odd terms with common denominator d^(2n+1) oddProd(n). -/
def numerator (a : ℤ) (d : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => (d : ℤ) ^ 2 *
      (((2*n+1 : ℕ) : ℤ) * numerator a d n + (oddProd n : ℤ) * a ^ (2*n+1))

def poly (t : ℚ) (n : ℕ) : ℚ :=
  (numerator t.num t.den n : ℚ) / ((t.den : ℚ) ^ (2*n+1) * (oddProd n : ℚ))

theorem oddProd_pos (n : ℕ) : 0 < oddProd n := by
  induction n with
  | zero => simp [oddProd]
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)

theorem poly_eq (t : ℚ) (n : ℕ) : (poly t n : ℝ) =
    ∑ i ∈ Finset.range n, (t : ℝ) ^ (2*i+1) / (2*(i : ℝ)+1) := by
  have hd : (t.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr t.pos.ne'
  induction n with
  | zero => simp [poly, numerator]
  | succ n ih =>
    have ho : (oddProd n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (oddProd_pos n).ne'
    have hn : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    rw [Finset.sum_range_succ, ← ih]
    simp only [poly, numerator, oddProd]
    push_cast
    rw [Rat.cast_def t, show 2 * (n+1) + 1 = 2*n+1+2 by omega, pow_add, div_pow]
    field_simp
    ring

def near (q : ℚ) (n : ℕ) : QI :=
  let t := (q-1)/(q+1)
  around (2 * poly t n) (2 * (|t| ^ (2*n+1) / (1 - t^2)))

theorem holds_near (q : ℚ) (n : ℕ) (hq : 0 < q) : (near q n).Holds (Real.log (q : ℝ)) := by
  let t := (q-1)/(q+1)
  have ht : (t : ℝ) = ((q : ℝ)-1)/(q+1) := by
    simp only [t, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
  have hq' : 0 < (q : ℝ) := Rat.cast_pos.mpr hq
  have hp : 0 < (q : ℝ) + 1 := by positivity
  have hlt : |(t : ℝ)| < 1 := by
    rw [ht, abs_lt, lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> linarith
  have he : (1 + (t : ℝ)) / (1 - (t : ℝ)) = q := by
    rw [div_eq_iff (sub_ne_zero.mpr (abs_lt.mp hlt).2.ne'), ht]
    field_simp
    ring
  have h := Real.sum_range_sub_log_div_le hlt n
  rw [he, ← poly_eq] at h
  change (around (2 * poly t n) (2 * (|t| ^ (2*n+1) / (1 - t^2)))).Holds _
  rw [holds_around]
  simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow, Rat.cast_abs,
    Rat.cast_ofNat, Rat.cast_one]
  rw [show Real.log (q : ℝ) - 2 * (poly t n : ℝ) =
    2 * (1/2 * Real.log (q : ℝ) - (poly t n : ℝ)) by ring, abs_mul,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Binary range reduction. Correctness only uses the exact scale identity. -/
def shift (q : ℚ) : ℤ := (q.num.natAbs.log2 : ℤ) - (q.den.log2 : ℤ)

def atPoint (q : ℚ) (n : ℕ) : QI :=
  near (q / (2 : ℚ) ^ shift q) n + (near 2 n).scale (shift q)

theorem holds_atPoint (q : ℚ) (n : ℕ) (hq : 0 < q) :
    (atPoint q n).Holds (Real.log (q : ℝ)) := by
  have hp : 0 < q / (2 : ℚ) ^ shift q := div_pos hq (by positivity)
  have h := (holds_near _ n hp).add ((holds_near 2 n (by norm_num)).scale (shift q))
  have hq' : (q : ℝ) ≠ 0 := (Rat.cast_pos.mpr hq).ne'
  simp only [Rat.cast_intCast, Rat.cast_div, Rat.cast_zpow, Rat.cast_ofNat] at h
  rw [Real.log_div hq' (by positivity), Real.log_zpow, sub_add_cancel] at h
  exact h

end Logarithm

/-- Enclose logarithms on a positive interval using the first n odd terms. -/
def log (a : QI) (n : ℕ) : QI :=
  ⟨(Logarithm.atPoint a.lo n).lo, (Logarithm.atPoint a.hi n).hi⟩

theorem Holds.log {a : QI} {x : ℝ} (ha : a.Holds x) (n : ℕ) (hp : 0 < a.lo) :
    (a.log n).Holds (Real.log x) := by
  have hl := Logarithm.holds_atPoint a.lo n hp
  have hu := Logarithm.holds_atPoint a.hi n (hp.trans_le ha.ordered)
  exact ⟨hl.1.trans (Real.log_le_log (Rat.cast_pos.mpr hp) ha.1),
    (Real.log_le_log (ha.pos hp) ha.2).trans hu.2⟩

end Erdos1045.QI
