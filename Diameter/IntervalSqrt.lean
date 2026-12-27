module

public import Diameter.Defs
public import Diameter.Interval
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Erdos1045.QI

variable {a b : QI} {x : ℝ}

/-- Integer endpoints after multiplying by a nonnegative integer scale. -/
def floorLo (a : QI) (d : ℕ) : ℤ := ⌊a.lo * d⌋

def ceilHi (a : QI) (d : ℕ) : ℤ := ⌈a.hi * d⌉

def round (a : QI) (d : ℕ) : QI := ⟨(a.floorLo d : ℚ) / d, (a.ceilHi d : ℚ) / d⟩

theorem Holds.scaled (ha : a.Holds x) (d : ℕ) :
    (a.floorLo d : ℝ) ≤ x * d ∧ x * d ≤ (a.ceilHi d : ℝ) := by
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right ha.1 (Nat.cast_nonneg d)),
    le_trans (mul_le_mul_of_nonneg_right ha.2 (Nat.cast_nonneg d)) ?_⟩
  · have h := Rat.cast_le (K := ℝ) |>.mpr (Int.floor_le (a.lo * d))
    simpa only [floorLo, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using h
  · have h := Rat.cast_le (K := ℝ) |>.mpr (Int.le_ceil (a.hi * d))
    simpa only [ceilHi, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using h

theorem Holds.round (ha : a.Holds x) (d : ℕ) (hd : 0 < d) : (a.round d).Holds x := by
  apply ha.weaken
  simp only [QI.round, floorLo, ceilHi, div_le_iff₀ (Nat.cast_pos.mpr hd : (0 : ℚ) < d),
    le_div_iff₀ (Nat.cast_pos.mpr hd : (0 : ℚ) < d)]
  exact ⟨Int.floor_le _, Int.le_ceil _⟩

/-- Certify proposed square-root endpoints by rational comparisons alone. -/
theorem Holds.sqrt_of_bounds (ha : a.Holds x)
    (hl : b.lo ^ 2 ≤ Max.max a.lo 0) (hu : a.hi ≤ b.hi ^ 2) (hp : 0 ≤ b.hi) :
    b.Holds (Real.sqrt x) := by
  constructor
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt']
    have h := (Rat.cast_le (K := ℝ)).mpr hl
    rw [Rat.cast_pow, Rat.cast_max, Rat.cast_zero] at h
    exact h.trans (max_le_max ha.1 le_rfl)
  · apply (Real.sqrt_le_left (Rat.cast_nonneg.mpr hp)).mpr
    exact ha.2.trans (by simpa only [Rat.cast_pow] using (Rat.cast_le (K := ℝ)).mpr hu)

/-- Integer part of the scaled square root, with the same convention as Real.sqrt
on a nonpositive input. -/
def sqrtTick (q : ℚ) (d : ℕ) : ℕ := Nat.sqrt ⌊max q 0 * (d : ℚ) ^ 2⌋₊

def sqrt (a : QI) (d : ℕ) : QI :=
  ⟨(sqrtTick a.lo d : ℚ) / d, ((sqrtTick a.hi d : ℚ) + 1) / d⟩

theorem sqrtTick_lower (q : ℚ) (d : ℕ) (hd : 0 < d) :
    ((sqrtTick q d : ℚ) / d) ^ 2 ≤ max q 0 := by
  rw [div_pow, div_le_iff₀ (by positivity)]
  let r : ℚ := max q 0 * (d : ℚ) ^ 2
  have hr : 0 ≤ r := mul_nonneg (le_max_right _ _) (sq_nonneg _)
  refine le_trans ?_ (Nat.floor_le hr)
  unfold sqrtTick
  exact_mod_cast Nat.sqrt_le' ⌊r⌋₊

theorem sqrtTick_upper (q : ℚ) (d : ℕ) (hd : 0 < d) :
    q ≤ (((sqrtTick q d : ℚ) + 1) / d) ^ 2 := by
  apply le_trans (le_max_left q 0)
  rw [div_pow, le_div_iff₀ (by positivity)]
  let r : ℚ := max q 0 * (d : ℚ) ^ 2
  have hr : r < ((⌊r⌋₊.sqrt.succ ^ 2 : ℕ) : ℚ) :=
    Nat.lt_of_floor_lt (Nat.lt_succ_sqrt' ⌊r⌋₊)
  simpa only [sqrtTick, r, Nat.cast_pow, Nat.cast_succ] using hr.le

theorem Holds.sqrt (ha : a.Holds x) (d : ℕ) (hd : 0 < d) :
    (a.sqrt d).Holds (Real.sqrt x) := by
  exact ha.sqrt_of_bounds (sqrtTick_lower a.lo d hd) (sqrtTick_upper a.hi d hd)
    (by change 0 ≤ ((sqrtTick a.hi d : ℚ) + 1) / d; positivity)

end Erdos1045.QI
