module

public import Diameter.MatrixBounds

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed

/-- The value of a scalar multiplied by a common scale lies in the interval
with this integer center and radius. -/
structure Ball where
  c : ℤ
  r : ℤ
  deriving DecidableEq, Repr

def Holds (A : Ball) (s x : ℝ) : Prop := |s * x - A.c| ≤ (A.r : ℝ)

instance : Zero Ball := ⟨⟨0,0⟩⟩
instance : Add Ball := ⟨fun a b => ⟨a.c + b.c, a.r + b.r⟩⟩
instance : Sub Ball := ⟨fun a b => ⟨a.c - b.c, a.r + b.r⟩⟩
instance : Neg Ball := ⟨fun a => ⟨-a.c, a.r⟩⟩

def rawMul (a b : Ball) : Ball :=
  ⟨a.c * b.c, |a.c| * b.r + |b.c| * a.r + a.r * b.r⟩

/-- A zero row coefficient skips the entire other factor. -/
def mul (a b : Ball) : Ball :=
  if a.c = 0 ∧ a.r = 0 then 0
  else if b.c = 0 ∧ b.r = 0 then 0
  else rawMul a b

instance : Mul Ball := ⟨mul⟩

theorem mul_eq (a b : Ball) : a * b = rawMul a b := by
  change mul a b = _
  unfold mul
  split
  · next h => simp only [rawMul, h.1, h.2, abs_zero, zero_mul, mul_zero, add_zero]; rfl
  · split
    · next h => simp only [rawMul, h.1, h.2, abs_zero, zero_mul, mul_zero, add_zero]; rfl
    · rfl

variable {s t x y : ℝ} {a b : Ball}

theorem zero (s : ℝ) : Holds 0 s 0 := by
  change |s * 0 - ((0 : ℤ) : ℝ)| ≤ ((0 : ℤ) : ℝ)
  simp

theorem Holds.add (ha : Holds a s x) (hb : Holds b s y) : Holds (a + b) s (x + y) := by
  change |s * (x+y) - (↑(a.c+b.c) : ℝ)| ≤ (↑(a.r+b.r) : ℝ)
  rw [Int.cast_add, Int.cast_add, mul_add, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem Holds.sub (ha : Holds a s x) (hb : Holds b s y) : Holds (a - b) s (x - y) := by
  change |s * (x-y) - (↑(a.c-b.c) : ℝ)| ≤ (↑(a.r+b.r) : ℝ)
  rw [Int.cast_sub, Int.cast_add, mul_sub, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add ha hb)

theorem Holds.neg (ha : Holds a s x) : Holds (-a) s (-x) := by
  change |s * (-x) - (↑(-a.c) : ℝ)| ≤ (a.r : ℝ)
  rw [Int.cast_neg, mul_neg, neg_sub_neg, abs_sub_comm]
  exact ha

theorem Holds.mul (ha : Holds a s x) (hb : Holds b t y) : Holds (a * b) (s*t) (x*y) := by
  rw [mul_eq, Holds, rawMul]
  simp only [Int.cast_mul, Int.cast_add, Int.cast_abs]
  have he : s*t * (x*y) - (a.c : ℝ)*b.c =
      (a.c : ℝ)*(t*y-b.c) + (b.c : ℝ)*(s*x-a.c) + (s*x-a.c)*(t*y-b.c) := by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

def sum {κ : Type*} (T : Finset κ) (f : κ → Ball) : Ball :=
  ⟨∑ i ∈ T, (f i).c, ∑ i ∈ T, (f i).r⟩

theorem holds_sum {κ : Type*} {T : Finset κ} {f : κ → Ball} {g : κ → ℝ}
    (h : ∀ i ∈ T, Holds (f i) s (g i)) : Holds (sum T f) s (∑ i ∈ T, g i) := by
  simp only [Holds, sum, Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

/-- Rounding is confined to the inputs to a product. Within a fixed degree,
the common scale makes addition and multiplication integral. -/
def scale : ℕ := 10000000000000000000000

def quantize (I : QI) : Ball :=
  let l := I.floorLo scale
  ⟨l, I.ceilHi scale - l⟩

theorem quantize_holds {I : QI} (h : I.Holds x) : Holds (quantize I) scale x := by
  obtain ⟨hl, hu⟩ := h.scaled scale
  simp only [quantize, Holds, Int.cast_sub, abs_le]
  rw [mul_comm (scale : ℝ)]
  constructor <;> linarith only [hl, hu]

def one : Ball := ⟨scale,0⟩

theorem one_holds : Holds one scale 1 := by simp [one, Holds]

/-- A grid test with no rational operations on the assembled entries. -/
def Fits (p : ℕ) (a : Ball) (c : ℤ) : Prop :=
  |1000000000 * a.c + (p : ℤ) * c| + 1000000000 * a.r ≤ p

instance (p : ℕ) (a : Ball) (c : ℤ) : Decidable (Fits p a c) := by unfold Fits; infer_instance

theorem Fits.bound {p : ℕ} {c : ℤ} (hf : Fits p a c) (hp : 0 < p) (ha : Holds a p x) :
    |1000000000 * x + (c : ℝ)| ≤ 1 := by
  have h : |1000000000 * (a.c : ℝ) + (p : ℝ) * c| + 1000000000 * (a.r : ℝ) ≤ p := by
    unfold Fits at hf
    exact_mod_cast hf
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  apply le_of_mul_le_mul_left _ hp'
  rw [mul_one, ← show |(p : ℝ) * (1000000000 * x + (c : ℝ))| =
    (p : ℝ) * |1000000000 * x + (c : ℝ)| by rw [abs_mul, abs_of_pos hp']]
  have he : (p : ℝ) * (1000000000 * x + (c : ℝ)) =
      (1000000000 * (a.c : ℝ) + (p : ℝ) * c) + 1000000000 * ((p : ℝ) * x - a.c) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000)]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by norm_num))).trans h

end Erdos1045.SecantMatrix.Fixed
