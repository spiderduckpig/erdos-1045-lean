module

public import Diameter.StationarySampling

/-! # Integer evaluation of the stationary system at grid points -/

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Erdos1045.Stationary.Grid

variable {n : ℕ}

abbrev Directions (n : ℕ) := Fin n → Bool → ℤ

def Z (Y : Input n) (i : Fin n) (b : Bool) : ℤ := Y (.inl (i,b))

def L (Y : Input n) (k : Fin n) : ℤ := Y (.inr (.inl k))

def G (Y : Input n) (k : Fin 3) : ℤ := Y (.inr (.inr k))

def diff (Y : Input n) (i j : Fin n) (b : Bool) : ℤ := Z Y i b - Z Y j b

def denom (Y : Input n) (i j : Fin n) : ℤ := diff Y i j false ^ 2 + diff Y i j true ^ 2

def logPart (Y : Input n) (i j : Fin n) (b : Bool) : ℤ :=
  2 * S^2 * diff Y i j b / denom Y i j

def integerFrame (W : Directions n) (k : Fin 3) (i : Fin n) (b : Bool) : ℤ :=
  if k = 0 then (if b then 0 else S)
  else if k = 1 then (if b then S else 0)
  else if b then W i false else -W i true

def contactPart (Y : Input n) (e : Edges n) (i k : Fin n) (b : Bool) : ℤ :=
  let p := e k
  let t := L Y k * diff Y p.1 p.2 b
  (if i = p.1 then t else 0) - (if i = p.2 then t else 0)

def vertex (e : Edges n) (W : Directions n) (Y : Input n) (i : Fin n) (b : Bool) : ℤ :=
  4 * S * sumInt (fun j => logPart Y i j b) -
  2 * sumInt (fun k => contactPart Y e i k b) -
  4 * sumInt (fun k => G Y k * integerFrame W k i b)

def gaugeEq (W : Directions n) (Y : Input n) (k : Fin 3) : ℤ :=
  -4 * sumInt (fun i => Z Y i false * integerFrame W k i false +
    Z Y i true * integerFrame W k i true)

/-- Every output row has denominator `4 * 10^96`. Only the logarithmic term
uses integer division. Its value at the zero diagonal is exactly zero. -/
def eval (e : Edges n) (W : Directions n) (Y : Input n) : Input n
  | .inl (i,b) => vertex e W Y i b
  | .inr (.inl k) => 4 * S^2 - denom Y (e k).1 (e k).2
  | .inr (.inr k) => gaugeEq W Y k

def Nearby (W : Directions n) (w : Fin n → ℂ) : Prop :=
  ∀ i b, |10^48 * coord (w i) b - (W i b : ℝ)| ≤ 1

def Small (Y : Input n) : Prop :=
  ∀ i, |Y i| ≤ 100 * S

theorem Nearby.frame {W : Directions n} {w : Fin n → ℂ} (hw : Nearby W w)
    (k : Fin 3) (i : Fin n) (b : Bool) :
    |10^48 * coord (Stationary.frame w k i) b - (integerFrame W k i b : ℝ)| ≤ 1 := by
  have hx := hw i false
  have hy := hw i true
  simp only [coord, Bool.false_eq_true, ite_false, ite_true] at hx hy
  norm_num at hx hy
  fin_cases k <;> cases b <;> norm_num [Stationary.frame, integerFrame, S, coord]
  · rw [add_comm, ← sub_eq_add_neg, abs_sub_comm]
    exact hy
  · exact hx

theorem int_div_round (a d : ℤ) (hd : 0 ≤ d) :
    |(a : ℝ) / (d : ℝ) - ((a / d : ℤ) : ℝ)| ≤ 1 := by
  rcases hd.eq_or_lt with h | h
  · subst d
    norm_num
  have hv : 0 < (d : ℝ) := Int.cast_pos.mpr h
  have hr : 0 ≤ ((a % d : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg a h.ne'
  have hu : ((a % d : ℤ) : ℝ) < (d : ℝ) := by exact_mod_cast Int.emod_lt_of_pos a h
  have he : (d : ℝ) * ((a/d : ℤ) : ℝ) + ((a%d : ℤ) : ℝ) = a := by
    exact_mod_cast Int.mul_ediv_add_emod a d
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hv, div_le_iff₀ hv]
  constructor <;> linarith

theorem point_coord (Y : Input n) (i : Fin n) (b : Bool) :
    coord (points (decode Y) i) b = (Z Y i b : ℝ) / 10^48 := by cases b <;> rfl

theorem chord_coord (Y : Input n) (i j : Fin n) (b : Bool) :
    coord (points (decode Y) i - points (decode Y) j) b = (diff Y i j b : ℝ) / 10^48 := by
  rw [diff, Int.cast_sub, sub_div, ← point_coord, ← point_coord]
  cases b <;> rfl

theorem denom_eq (Y : Input n) (i j : Fin n) :
    normSq (points (decode Y) i - points (decode Y) j) = (denom Y i j : ℝ) / 10^96 := by
  rw [normSq_apply]
  let z := points (decode Y) i - points (decode Y) j
  change coord z false * coord z false + coord z true * coord z true = _
  dsimp only [z]
  rw [chord_coord, chord_coord, denom, Int.cast_add, Int.cast_pow, Int.cast_pow]
  ring

theorem log_coord (p : ℂ) (b : Bool) :
    coord (conj (2 / p)) b = 2 * coord p b / normSq p := by
  cases b <;> simp [coord, Complex.div_re, Complex.div_im]
  rw [neg_div, neg_neg]

theorem logPart_error (Y : Input n) (i j : Fin n) (b : Bool) :
    |10^48 * coord (conj (2 / (points (decode Y) i - points (decode Y) j))) b -
      (logPart Y i j b : ℝ)| ≤ 1 := by
  rw [log_coord, chord_coord, denom_eq, div_div_eq_mul_div]
  have h := int_div_round (2 * S^2 * diff Y i j b) (denom Y i j)
    (by unfold denom; positivity)
  have he : (10:ℝ)^48 * (2 * ((diff Y i j b : ℝ)/10^48) * 10^96 / (denom Y i j : ℝ)) =
      ((2 * S^2 * diff Y i j b : ℤ) : ℝ) / (denom Y i j : ℝ) := by
    simp only [S, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  rw [he]
  exact h

end Erdos1045.Stationary.Grid
