module

public import Diameter.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos1045

/-- A rational closed interval. Reversed endpoints represent the empty set. -/
structure QI where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace QI

def Holds (a : QI) (x : ℝ) : Prop := (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

def point (q : ℚ) : QI := ⟨q, q⟩

def around (c r : ℚ) : QI := ⟨c - r, c + r⟩

def Away (a : QI) : Prop := 0 < a.lo ∨ a.hi < 0

instance (a : QI) : Decidable a.Away := by unfold Away; infer_instance

instance : Add QI := ⟨fun a b => ⟨a.lo + b.lo, a.hi + b.hi⟩⟩

instance : Neg QI := ⟨fun a => ⟨-a.hi, -a.lo⟩⟩

instance : Sub QI := ⟨fun a b => a + -b⟩

def hull (a b : QI) : QI := ⟨min a.lo b.lo, max a.hi b.hi⟩

def inter (a b : QI) : QI := ⟨max a.lo b.lo, min a.hi b.hi⟩

def lower (a b : QI) : QI := ⟨min a.lo b.lo, min a.hi b.hi⟩

def upper (a b : QI) : QI := ⟨max a.lo b.lo, max a.hi b.hi⟩

def scale (q : ℚ) (a : QI) : QI :=
  ⟨min (q * a.lo) (q * a.hi), max (q * a.lo) (q * a.hi)⟩

instance : Mul QI := ⟨fun a b => hull (scale a.lo b) (scale a.hi b)⟩

instance : Inv QI := ⟨fun a => ⟨a.hi⁻¹, a.lo⁻¹⟩⟩

instance : Div QI := ⟨fun a b => a * b⁻¹⟩

def abs (a : QI) : QI := ⟨max 0 (max a.lo (-a.hi)), max (-a.lo) a.hi⟩

def sq (a : QI) : QI := ⟨a.abs.lo ^ 2, a.abs.hi ^ 2⟩

def pow (a : QI) : ℕ → QI
  | 0 => point 1
  | n+1 => a.pow n * a

def sum {ι : Type*} (s : Finset ι) (f : ι → QI) : QI :=
  ⟨∑ i ∈ s, (f i).lo, ∑ i ∈ s, (f i).hi⟩

variable {a b : QI} {x y : ℝ}

theorem holds_point (q : ℚ) : (point q).Holds q := ⟨le_rfl, le_rfl⟩

theorem holds_around {c r : ℚ} :
    (around c r).Holds x ↔ |x - (c : ℝ)| ≤ (r : ℝ) := by
  simp only [Holds, around, Rat.cast_sub, Rat.cast_add, abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith

theorem Holds.ordered (ha : a.Holds x) : a.lo ≤ a.hi :=
  Rat.cast_le.mp (ha.1.trans ha.2)

theorem Holds.weaken (ha : a.Holds x) (h : b.lo ≤ a.lo ∧ a.hi ≤ b.hi) : b.Holds x :=
  ⟨(Rat.cast_le.mpr h.1).trans ha.1, ha.2.trans (Rat.cast_le.mpr h.2)⟩

theorem Holds.lt_of_hi_lt_lo (ha : a.Holds x) (hb : b.Holds y) (h : a.hi < b.lo) :
    x < y := lt_of_le_of_lt ha.2 ((Rat.cast_lt.mpr h).trans_le hb.1)

theorem Holds.le_of_hi_le_lo (ha : a.Holds x) (hb : b.Holds y) (h : a.hi ≤ b.lo) :
    x ≤ y := ha.2.trans ((Rat.cast_le.mpr h).trans hb.1)

theorem Holds.pos (ha : a.Holds x) (h : 0 < a.lo) : 0 < x :=
  lt_of_lt_of_le (Rat.cast_pos.mpr h) ha.1

theorem Holds.nonneg (ha : a.Holds x) (h : 0 ≤ a.lo) : 0 ≤ x :=
  (Rat.cast_nonneg.mpr h).trans ha.1

theorem Holds.ne_zero (ha : a.Holds x) (h : a.Away) : x ≠ 0 := by
  rcases h with h | h
  · exact (ha.pos h).ne'
  · exact (lt_of_le_of_lt ha.2 (Rat.cast_lt_zero.mpr h)).ne

theorem Holds.add (ha : a.Holds x) (hb : b.Holds y) : (a + b).Holds (x + y) := by
  change ((↑(a.lo + b.lo) : ℝ) ≤ x + y ∧ x + y ≤ (↑(a.hi + b.hi) : ℝ))
  rw [Rat.cast_add, Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem Holds.neg (ha : a.Holds x) : (-a).Holds (-x) := by
  change ((↑(-a.hi) : ℝ) ≤ -x ∧ -x ≤ (↑(-a.lo) : ℝ))
  rw [Rat.cast_neg, Rat.cast_neg]
  exact ⟨neg_le_neg ha.2, neg_le_neg ha.1⟩

theorem Holds.sub (ha : a.Holds x) (hb : b.Holds y) : (a - b).Holds (x - y) := by
  rw [sub_eq_add_neg x y]
  exact ha.add hb.neg

theorem Holds.inter (ha : a.Holds x) (hb : b.Holds x) : (a.inter b).Holds x := by
  simp only [Holds, QI.inter, Rat.cast_max, Rat.cast_min]
  exact ⟨max_le ha.1 hb.1, le_min ha.2 hb.2⟩

theorem Holds.min (ha : a.Holds x) (hb : b.Holds y) : (a.lower b).Holds (min x y) := by
  simp only [Holds, lower, Rat.cast_min]
  exact ⟨min_le_min ha.1 hb.1, min_le_min ha.2 hb.2⟩

theorem Holds.max (ha : a.Holds x) (hb : b.Holds y) : (a.upper b).Holds (max x y) := by
  simp only [Holds, upper, Rat.cast_max]
  exact ⟨max_le_max ha.1 hb.1, max_le_max ha.2 hb.2⟩

theorem Holds.scale (ha : a.Holds x) (q : ℚ) : (a.scale q).Holds (q * x) := by
  simp only [Holds, QI.scale, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  rcases le_total 0 (q : ℝ) with h | h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left ha.1 h),
      (mul_le_mul_of_nonneg_left ha.2 h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left ha.2 h),
      (mul_le_mul_of_nonpos_left ha.1 h).trans (le_max_left _ _)⟩

theorem Holds.mul (ha : a.Holds x) (hb : b.Holds y) : (a * b).Holds (x * y) := by
  have hl := hb.scale a.lo
  have hu := hb.scale a.hi
  change (hull (QI.scale a.lo b) (QI.scale a.hi b)).Holds (x * y)
  simp only [Holds, hull, Rat.cast_min, Rat.cast_max]
  rcases le_total 0 y with h | h
  · exact ⟨(min_le_left _ _).trans (hl.1.trans (mul_le_mul_of_nonneg_right ha.1 h)),
      ((mul_le_mul_of_nonneg_right ha.2 h).trans hu.2).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (hu.1.trans (mul_le_mul_of_nonpos_right ha.2 h)),
      ((mul_le_mul_of_nonpos_right ha.1 h).trans hl.2).trans (le_max_left _ _)⟩

theorem Holds.inv (ha : a.Holds x) (h : a.Away) : (a⁻¹).Holds (x⁻¹) := by
  change ((↑(a.hi⁻¹) : ℝ) ≤ x⁻¹ ∧ x⁻¹ ≤ (↑(a.lo⁻¹) : ℝ))
  rw [Rat.cast_inv, Rat.cast_inv]
  rcases h with h | h
  · exact ⟨inv_anti₀ (ha.pos h) ha.2, inv_anti₀ (Rat.cast_pos.mpr h) ha.1⟩
  · have hh : (a.hi : ℝ) < 0 := Rat.cast_lt_zero.mpr h
    have hx := ha.2.trans_lt hh
    exact ⟨(inv_le_inv_of_neg hh hx).mpr ha.2,
      (inv_le_inv_of_neg hx (ha.1.trans_lt hx)).mpr ha.1⟩

theorem Holds.div (ha : a.Holds x) (hb : b.Holds y) (h : b.Away) : (a / b).Holds (x / y) := by
  rw [div_eq_mul_inv x y]
  exact ha.mul (hb.inv h)

theorem Holds.abs (ha : a.Holds x) : a.abs.Holds |x| := by
  simp only [Holds, QI.abs, Rat.cast_max, Rat.cast_neg, Rat.cast_zero]
  refine ⟨max_le (abs_nonneg x) (max_le (ha.1.trans (le_abs_self _))
    ((neg_le_neg ha.2).trans (neg_le_abs _))), abs_le.mpr ⟨?_, ha.2.trans (le_max_right _ _)⟩⟩
  exact neg_le.mp ((neg_le_neg ha.1).trans (le_max_left _ _))

theorem Holds.sq (ha : a.Holds x) : a.sq.Holds (x ^ 2) := by
  simp only [Holds, QI.sq, Rat.cast_pow]
  have hl : 0 ≤ (a.abs.lo : ℝ) := Rat.cast_nonneg.mpr (le_max_left _ _)
  rw [← sq_abs x]
  exact ⟨pow_le_pow_left₀ hl ha.abs.1 _, pow_le_pow_left₀ (abs_nonneg x) ha.abs.2 _⟩

theorem Holds.pow (ha : a.Holds x) (n : ℕ) : (a.pow n).Holds (x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, Rat.cast_one, QI.pow] using holds_point 1
  | succ n ih =>
    rw [pow_succ, QI.pow]
    exact ih.mul ha

theorem holds_sum {ι : Type*} {s : Finset ι} {f : ι → QI} {g : ι → ℝ}
    (h : ∀ i ∈ s, (f i).Holds (g i)) : (sum s f).Holds (∑ i ∈ s, g i) := by
  simp only [Holds, sum, Rat.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1),
    Finset.sum_le_sum (fun i hi => (h i hi).2)⟩

end QI
end Erdos1045
