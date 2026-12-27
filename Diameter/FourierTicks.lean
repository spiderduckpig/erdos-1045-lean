module

public import Diameter.Interval
public import Diameter.ConeDualDefs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
import Diameter.BuildGroup0181

/-!
# Outward rounding for split coefficients

Nonnegative rational summands are accumulated by separately bounding their
numerators. Signed coefficients use a difference of the resulting totals.
-/

@[expose] public section

namespace Erdos1045.Spectral.Prices

/-- Enclosure in units fixed by the surrounding expression. -/
structure Ticks where
  lo : ℕ
  hi : ℕ

namespace Ticks

def Holds (p : Ticks) (x : ℝ) : Prop := (p.lo : ℝ) ≤ x ∧ x ≤ (p.hi : ℝ)

def exactNat (k : ℕ) : Ticks := ⟨k,k⟩

def two (k : ℕ) : Ticks := ⟨k,k+2⟩

def add (p q : Ticks) : Ticks := ⟨p.lo + q.lo, p.hi + q.hi⟩

def scale (p : Ticks) (k : ℕ) : Ticks := ⟨k * p.lo, k * p.hi⟩

def quot (p q : Ticks) : Ticks := ⟨p.lo / q.hi, p.hi / q.lo + 1⟩

def mul (p q : Ticks) : Ticks := ⟨p.lo * q.lo, p.hi * q.hi⟩

def cap (p q : Ticks) : Ticks := ⟨min p.lo q.lo, min p.hi q.hi⟩

def cut (p q : Ticks) (d : ℕ) : QI :=
  ⟨(((p.lo : ℤ) - (q.hi : ℤ) : ℤ) : ℚ) / d,
   (((p.hi : ℤ) - (q.lo : ℤ) : ℤ) : ℚ) / d⟩

def box (p : Ticks) (d : ℕ) : QI := ⟨(p.lo : ℚ)/d, (p.hi : ℚ)/d⟩

variable {p q : Ticks} {x y : ℝ}

theorem exactNat_holds (k : ℕ) : (exactNat k).Holds k := ⟨le_rfl,le_rfl⟩

theorem zero_holds : (exactNat 0).Holds 0 := by simpa using exactNat_holds 0

theorem two_holds {k : ℕ} (h : (k:ℝ) ≤ x ∧ x ≤ (k:ℝ)+2) : (two k).Holds x := by
  simpa only [Holds, two, Nat.cast_add, Nat.cast_ofNat] using h

theorem Holds.nonneg (h : p.Holds x) : 0 ≤ x := (Nat.cast_nonneg _).trans h.1

theorem Holds.add (hp : p.Holds x) (hq : q.Holds y) : (p.add q).Holds (x+y) := by
  simp only [Holds, Ticks.add, Nat.cast_add]
  exact ⟨add_le_add hp.1 hq.1, add_le_add hp.2 hq.2⟩

theorem Holds.scale (hp : p.Holds x) (k : ℕ) : (p.scale k).Holds (k*x) := by
  simp only [Holds, Ticks.scale, Nat.cast_mul]
  exact ⟨mul_le_mul_of_nonneg_left hp.1 (by positivity),
    mul_le_mul_of_nonneg_left hp.2 (by positivity)⟩

theorem Holds.mul (hp : p.Holds x) (hq : q.Holds y) : (p.mul q).Holds (x*y) := by
  simp only [Holds, Ticks.mul, Nat.cast_mul]
  exact ⟨mul_le_mul hp.1 hq.1 (by positivity) hp.nonneg,
    mul_le_mul hp.2 hq.2 hq.nonneg (by positivity)⟩

theorem Holds.quot (hp : p.Holds x) (hq : q.Holds y) (hl : 0 < q.lo) :
    (p.quot q).Holds (x/y) := by
  have hl' : 0 < (q.lo : ℝ) := by exact_mod_cast hl
  have hy := hl'.trans_le hq.1
  refine ⟨(le_div_iff₀ hy).mpr ?_,(div_le_iff₀ hy).mpr ?_⟩
  · refine (mul_le_mul_of_nonneg_left hq.2 (Nat.cast_nonneg _)).trans (le_trans ?_ hp.1)
    exact_mod_cast Nat.div_mul_le_self p.lo q.hi
  · refine hp.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hq.1 (Nat.cast_nonneg _)))
    rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ p.hi hl).le

theorem Holds.cap (hp : p.Holds x) (hq : q.Holds y) : (p.cap q).Holds (min x y) := by
  simp only [Holds, Ticks.cap, Nat.cast_min]
  exact ⟨min_le_min hp.1 hq.1, min_le_min hp.2 hq.2⟩

theorem Holds.cut (hp : p.Holds x) (hq : q.Holds y) {d : ℕ} (hd : 0 < d) :
    (p.cut q d).Holds ((x-y)/d) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  simp only [QI.Holds, Ticks.cut, Rat.cast_div, Rat.cast_sub, Int.cast_sub, Int.cast_natCast,
    Rat.cast_natCast]
  exact ⟨div_le_div_of_nonneg_right (sub_le_sub hp.1 hq.2) hd'.le,
    div_le_div_of_nonneg_right (sub_le_sub hp.2 hq.1) hd'.le⟩

theorem Holds.box (hp : p.Holds x) {d : ℕ} (hd : 0 < d) :
    (p.box d).Holds (x/d) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  simp only [QI.Holds, Ticks.box, Rat.cast_div, Rat.cast_natCast]
  exact ⟨div_le_div_of_nonneg_right hp.1 hd'.le, div_le_div_of_nonneg_right hp.2 hd'.le⟩

end Ticks

end Erdos1045.Spectral.Prices
