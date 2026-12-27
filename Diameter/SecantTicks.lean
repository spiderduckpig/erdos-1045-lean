module

public import Diameter.Defs
public import Diameter.SecantPrice

/-!
# Integer bounds for a pair of secant chords

At a fixed scale each vertex component is within one unit of an integer.
The errors below bound both projected products and squared lengths using
integer arithmetic only.
-/

@[expose] public section

namespace Erdos1045.Secant.Price

open Real

structure Tick where
  x : ℤ
  y : ℤ

instance : Sub Tick := ⟨fun a b ↦ ⟨a.x - b.x, a.y - b.y⟩⟩

def Tick.Near (d : Tick) (z : ℂ) (r : ℝ) : Prop :=
  |z.re - d.x| ≤ r ∧ |z.im - d.y| ≤ r

def err (d f : Tick) : ℤ := 2 * (|d.x| + |d.y| + |f.x| + |f.y|) + 8

def low (d : Tick) : ℤ := d.x ^ 2 + d.y ^ 2 - err d d

def high (d : Tick) : ℤ := d.x ^ 2 + d.y ^ 2 + err d d

def dotLo (d f : Tick) : ℤ := d.x * f.x + d.y * f.y - err d f

def areaHi (d f : Tick) : ℤ := |d.y * f.x - d.x * f.y| + err d f

variable {d f : Tick} {z w : ℂ}

theorem Tick.Near.sub (hz : d.Near z 1) (hw : f.Near w 1) : (d - f).Near (z - w) 2 := by
  constructor
  · change |(z - w).re - ((d.x - f.x : ℤ) : ℝ)| ≤ 2
    rw [Complex.sub_re, Int.cast_sub, sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add hz.1 hw.1).trans_eq (by norm_num))
  · change |(z - w).im - ((d.y - f.y : ℤ) : ℝ)| ≤ 2
    rw [Complex.sub_im, Int.cast_sub, sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add hz.2 hw.2).trans_eq (by norm_num))

private theorem mul_error {a b x y : ℝ} (ha : |a - x| ≤ 2) (hb : |b - y| ≤ 2) :
    |a * b - x * y| ≤ 2 * (|x| + |y|) + 4 := by
  have h : a * b - x * y = (a - x) * (b - y) + (a - x) * y + x * (b - y) := by ring
  rw [h]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul, abs_mul, abs_mul]
  linarith only [mul_le_mul ha hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2),
    mul_le_mul_of_nonneg_right ha (abs_nonneg y), mul_le_mul_of_nonneg_left hb (abs_nonneg x)]

theorem Tick.Near.dot_bounds (hz : d.Near z 2) (hw : f.Near w 2) :
    |dot z w - ((d.x * f.x + d.y * f.y : ℤ) : ℝ)| ≤ err d f := by
  unfold dot err
  push_cast
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  linarith only [mul_error hz.1 hw.1, mul_error hz.2 hw.2]

theorem Tick.Near.dot_lo (hz : d.Near z 2) (hw : f.Near w 2) :
    (dotLo d f : ℝ) ≤ dot z w := by
  rw [dotLo, Int.cast_sub]
  linarith only [(abs_le.mp (hz.dot_bounds hw)).1]

theorem Tick.Near.norm_bounds (hz : d.Near z 2) :
    (low d : ℝ) ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ (high d : ℝ) := by
  have h := abs_le.mp (hz.dot_bounds hz)
  rw [low, high, Int.cast_add, Int.cast_sub, Complex.sq_norm, Complex.normSq_apply]
  simp only [dot, sq] at h ⊢
  constructor <;> linarith only [h.1, h.2]

theorem Tick.Near.area_hi (hz : d.Near z 2) (hw : f.Near w 2) :
    |area z w| ≤ (areaHi d f : ℝ) := by
  have h : |area z w - ((d.y * f.x - d.x * f.y : ℤ) : ℝ)| ≤ err d f := by
    unfold area err
    push_cast
    rw [sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    linarith only [mul_error hz.2 hw.1, mul_error hz.1 hw.2]
  rw [areaHi, Int.cast_add, Int.cast_abs]
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans h]

/-- A single integer check for the two price constraints. -/
def Pass (d f : Tick) (p q c s l k r : ℤ) : Prop :=
  let D := (q + l) ^ 2 + (q - l) * (k + l)
  let H := D - 2 * (q - l) * (k - q)
  let A := c * dotLo d f - s * areaHi d f
  0 ≤ l ∧ l < q ∧ 0 ≤ k ∧ 0 ≤ c ∧ 0 ≤ s ∧ 0 < dotLo d f ∧ 0 ≤ A ∧
  (2 * l * r) ^ 2 * high f ≤ ((3 * q - l) * p) ^ 2 * low d ∧
  (H * p) ^ 2 * (high d * high f) ≤ D ^ 2 * A ^ 2

instance (d f : Tick) (p q c s l k r : ℤ) : Decidable (Pass d f p q c s l k r) := by
  unfold Pass
  dsimp only
  infer_instance

variable {p q c s l k r : ℤ} {b : ℝ}

theorem Pass.sound (h : Pass d f p q c s l k r) (hz : d.Near z 2) (hw : f.Near w 2)
    (hb : b < π / 2) (hp : 0 < (p : ℝ)) (hq : 0 < (q : ℝ))
    (hc : (c : ℝ) ≤ p * cos b) (hs : (p : ℝ) * sin b ≤ s) :
    PairTest (z / w) b ((r : ℝ) / p) ((l : ℝ) / q) ((k : ℝ) / q) := by
  obtain ⟨hl, hq', hk, hc', hs', ha, hu, hr, hD⟩ := h
  have ha' : 0 < dot z w := lt_of_lt_of_le (by exact_mod_cast ha) (hz.dot_lo hw)
  have huv : ((c * dotLo d f - s * areaHi d f : ℤ) : ℝ) ≤ c * dot z w - s * |area z w| := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul]
    exact sub_le_sub
      (mul_le_mul_of_nonneg_left (hz.dot_lo hw) (by exact_mod_cast hc'))
      (mul_le_mul_of_nonneg_left (hz.area_hi hw) (by exact_mod_cast hs'))
  have hu' : 0 ≤ ((c * dotLo d f - s * areaHi d f : ℤ) : ℝ) := by exact_mod_cast hu
  refine squared hb hp hq hc hs (by exact_mod_cast hl) (by exact_mod_cast hq')
    (by exact_mod_cast hk) ha' (hu'.trans huv) ?_ ?_
  · refine (mul_le_mul_of_nonneg_left hw.norm_bounds.2 (sq_nonneg _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz.norm_bounds.1 (sq_nonneg _))
    exact_mod_cast hr
  · dsimp only
    have hzw := mul_le_mul hz.norm_bounds.2 hw.norm_bounds.2 (sq_nonneg _)
      ((sq_nonneg _).trans hz.norm_bounds.2)
    refine (mul_le_mul_of_nonneg_left hzw (sq_nonneg _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu' huv 2) (sq_nonneg _))
    exact_mod_cast hD

end Erdos1045.Secant.Price
