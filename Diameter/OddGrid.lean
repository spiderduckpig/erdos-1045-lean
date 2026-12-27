module

public import Diameter.Defs
public import Diameter.IntervalPi
public import Diameter.RegularPriceData
public import Diameter.PerimeterBridge

/-!
# Integer enclosures for the short layers

Each block of the witness holds two trigonometric proposal values and a
nonnegative mass. The trigonometric enclosures are checked at the first
angle with a Taylor estimate, then propagated by the addition formulas.
-/

@[expose] public section

namespace Erdos1045.OddCase.Grid

open Finset Perimeter
open scoped Real

def D : ℕ := 10 ^ 12

theorem D_pos : 0 < D := by decide

theorem D_pos_real : 0 < (D : ℝ) := by exact_mod_cast D_pos

/-- Index one is the least significant block. -/
def entry (w j : ℕ) := w >>> (160 * (j - 1))
def sinCenter (w j : ℕ) := entry w j % (2 ^ 40)
def cosCenter (w j : ℕ) := (entry w j >>> 40) % (2 ^ 40)
def mass (w j : ℕ) := (entry w j >>> 80) % (2 ^ 80)
def radius (j : ℕ) := 8 * j ^ 2
def sl (w j : ℕ) := sinCenter w j - radius j
def su (w j : ℕ) := sinCenter w j + radius j
def cl (w j : ℕ) := cosCenter w j - radius j
def cu (w j : ℕ) := cosCenter w j + radius j

def start (n w : ℕ) : Bool :=
  let s := QI.sinPi (1 / n) 16
  let c := QI.cosPi (1 / n) 16
  decide ((sl w 1 : ℤ) ≤ s.floorLo D ∧ s.ceilHi D ≤ su w 1 ∧
          (cl w 1 : ℤ) ≤ c.floorLo D ∧ c.ceilHi D ≤ cu w 1)

def step (w j : ℕ) : Bool :=
  decide (sl w (j+1) * D ≤ sl w j * cl w 1 + cl w j * sl w 1 ∧
          su w j * cu w 1 + cu w j * su w 1 ≤ su w (j+1) * D ∧
          cl w (j+1) * D + su w j * su w 1 ≤ cl w j * cl w 1 ∧
          cu w j * cu w 1 ≤ cu w (j+1) * D + sl w j * sl w 1)

def angles (n w : ℕ) : Bool :=
  start n w && QI.allN (fun i => step w (i+1)) (n/4 - 1)

structure Bounds (n w j : ℕ) : Prop where
  sin_lo : (sl w j : ℝ) ≤ Real.sin (angle n j) * D
  sin_hi : Real.sin (angle n j) * D ≤ su w j
  cos_lo : (cl w j : ℝ) ≤ Real.cos (angle n j) * D
  cos_hi : Real.cos (angle n j) * D ≤ cu w j

variable {n w j : ℕ}

theorem start_sound (h : start n w = true) : Bounds n w 1 := by
  have hs := (QI.holds_sinPi (1 / n) 16).scaled D
  have hc := (QI.holds_cosPi (1 / n) 16).scaled D
  have he : ((↑(1 / (n : ℚ)) : ℝ) * π) = angle n 1 := by
    unfold angle
    push_cast
    ring
  rw [he] at hs hc
  unfold start at h
  obtain ⟨hsl, hsu, hcl, hcu⟩ := of_decide_eq_true h
  exact ⟨le_trans (by exact_mod_cast hsl) hs.1, hs.2.trans (by exact_mod_cast hsu),
    le_trans (by exact_mod_cast hcl) hc.1, hc.2.trans (by exact_mod_cast hcu)⟩

theorem Bounds.step (hj : Bounds n w j) (h₁ : Bounds n w 1)
    (h : Grid.step w j = true) : Bounds n w (j+1) := by
  have hD := D_pos_real
  have hsj := (Nat.cast_nonneg (α := ℝ) _).trans hj.sin_lo
  have hcj := (Nat.cast_nonneg (α := ℝ) _).trans hj.cos_lo
  have hs₁ := (Nat.cast_nonneg (α := ℝ) _).trans h₁.sin_lo
  have hc₁ := (Nat.cast_nonneg (α := ℝ) _).trans h₁.cos_lo
  obtain ⟨hsl, hsu, hcl, hcu⟩ := of_decide_eq_true h
  have lower := add_le_add (mul_le_mul hj.sin_lo h₁.cos_lo (by positivity) hsj)
    (mul_le_mul hj.cos_lo h₁.sin_lo (by positivity) hcj)
  have upper := add_le_add (mul_le_mul hj.sin_hi h₁.cos_hi hc₁ (by positivity))
    (mul_le_mul hj.cos_hi h₁.sin_hi hs₁ (by positivity))
  have lower' := sub_le_sub (mul_le_mul hj.cos_lo h₁.cos_lo (by positivity) hcj)
    (mul_le_mul hj.sin_hi h₁.sin_hi hs₁ (by positivity))
  have upper' := sub_le_sub (mul_le_mul hj.cos_hi h₁.cos_hi hc₁ (by positivity))
    (mul_le_mul hj.sin_lo h₁.sin_lo (by positivity) hsj)
  constructor <;> rw [angle_add] <;> apply le_of_mul_le_mul_right _ hD
  · rw [Real.sin_add]
    exact (le_trans (by exact_mod_cast hsl) lower).trans_eq (by ring)
  · rw [Real.sin_add]
    exact (by ring : _ = _).trans_le (upper.trans (by exact_mod_cast hsu))
  · rw [Real.cos_add]
    refine (le_trans (le_sub_iff_add_le.mpr ?_) lower').trans_eq (by ring)
    exact_mod_cast hcl
  · rw [Real.cos_add]
    refine (by ring : _ = _).trans_le (upper'.trans (sub_le_iff_le_add.mpr ?_))
    exact_mod_cast hcu

theorem angles_sound (h : angles n w = true) (hj : 1 ≤ j) (hj' : j ≤ n / 4) :
    Bounds n w j := by
  rw [angles, Bool.and_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  have ha := start_sound h₁
  induction j, hj using Nat.le_induction with
  | base => exact ha
  | succ j hj ih =>
    have hs := QI.allN_iff.mp h₂ (j-1) (by omega)
    rw [Nat.sub_add_cancel hj] at hs
    exact (ih (by omega)).step ha hs

end Erdos1045.OddCase.Grid
