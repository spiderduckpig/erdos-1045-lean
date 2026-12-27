module

public import Diameter.Defs
public import Diameter.IntervalComplex
public import Diameter.IntervalFinite
public import Diameter.FiltersGrid
public import Diameter.TailComplete
public import Diameter.TailPairs
import Diameter.BuildAfterFrozenActualSlots

@[expose] public section

namespace Erdos1045.Filters.ChordFourth

open Finset Spectral

structure XY where
  x : ℤ
  y : ℤ

instance : Sub XY := ⟨fun a b => ⟨a.x-b.x, a.y-b.y⟩⟩

structure Track where
  xs : ℕ
  ys : ℕ

structure Input where
  W : Track
  C : Track
  F : XY

def S : ℕ := 10000000000

def atDigit (v i : ℕ) : ℤ :=
  (((v >>> (40*i)) &&& 1099511627775 : ℕ) : ℤ) - 549755813888

def Track.get (u : Track) (i : ℕ) : XY := ⟨atDigit u.xs i, atDigit u.ys i⟩

def close (t : ℤ) (x r : ℝ) := |x * S - (t:ℝ)| ≤ r
def XY.Near (u : XY) (z : ℂ) (r : ℝ) := close u.x z.re r ∧ close u.y z.im r

def fits (t : ℤ) (a : QI) (r : ℤ) : Prop := t-r ≤ a.floorLo S ∧ a.ceilHi S ≤ t+r
def XY.Fits (u : XY) (a : CQI) (r : ℤ) := fits u.x a.re r ∧ fits u.y a.im r
instance (u : XY) (a : CQI) (r : ℤ) : Decidable (u.Fits a r) := by
  unfold XY.Fits fits
  infer_instance

def cell (t r : ℤ) : QI := ⟨((t:ℚ)-r)/S, ((t:ℚ)+r)/S⟩
def XY.range (u : XY) (r : ℤ) : CQI := ⟨cell u.x r, cell u.y r⟩
def XY.box (u : XY) : CQI := u.range 1

def root (n i : ℕ) := CQI.cisPi (2*(i:ℚ)/n) 32
def q (m x i : ℕ) : QI :=
  let a := (Grid.amp (2*m)).round S
  if sign m x i then a else -a

def sumZ (f : ℕ → CQI) : ℕ → CQI
  | 0 => CQI.point 0 0
  | n+1 => sumZ f n + f n

def mean (m x : ℕ) (a : Input) : CQI :=
  (sumZ (fun i => (a.W.get i).box.conj.scale (q m x i)) (2*m)).scale (QI.point (1/((2*m:ℕ):ℚ)))

def inc (m x : ℕ) (a : Input) (i : ℕ) : CQI :=
  let w := (a.W.get i).box
  let p := (a.F.range 6 * w).im.scale 2
  let h : CQI := ⟨p.scale (1/((2*m:ℕ):ℚ)), (-q m x i).scale (1/((2*m:ℕ):ℚ))⟩
  h * ((a.W.get (i+1)).box - w)

def Valid (m x : ℕ) (a : Input) : Prop :=
  ((Grid.halfAngle (2*m)).cos 20).Away ∧
  QI.allN (fun i => decide ((a.W.get i).Fits (root (2*m) i) 1)) (2*m) = true ∧
  a.F.Fits (mean m x a) 6 ∧ (a.C.get 0).x = 0 ∧ (a.C.get 0).y = 0 ∧
  QI.allN (fun i => decide ((a.C.get (i+1) - a.C.get i).Fits (inc m x a i) 2)) (2*m-1) = true

instance (m x : ℕ) (a : Input) : Decidable (Valid m x a) := by unfold Valid; infer_instance

variable {r : ℤ} {a : QI} {b : CQI} {t : ℤ} {x : ℝ} {z : ℂ} {u : XY}

theorem fits.sound (h : fits t a r) (ha : a.Holds x) : close t x r := by
  obtain ⟨hl, hu⟩ := ha.scaled S
  have h₁ : (t:ℝ)-r ≤ a.floorLo S := by exact_mod_cast h.1
  have h₂ : (a.ceilHi S:ℝ) ≤ t + (r:ℝ) := by exact_mod_cast h.2
  rw [close, abs_le]
  constructor <;> linarith only [hl, hu, h₁, h₂]

theorem XY.Fits.sound (h : u.Fits b r) (ha : b.Holds z) : u.Near z r :=
  ⟨h.1.sound ha.1, h.2.sound ha.2⟩

theorem close.cell (h : close t x r) : (cell t r).Holds x := by
  have hp : (0:ℝ) < S := by norm_num [S]
  simp only [QI.Holds, ChordFourth.cell, Rat.cast_div, Rat.cast_sub,
    Rat.cast_intCast, Rat.cast_natCast, Rat.cast_add, div_le_iff₀ hp, le_div_iff₀ hp]
  rcases abs_le.mp h with ⟨hl, hu⟩
  constructor <;> linarith only [hl,hu]

theorem XY.Near.range (h : u.Near z r) : (u.range r).Holds z := ⟨h.1.cell, h.2.cell⟩

theorem XY.Near.box (h : u.Near z 1) : u.box.Holds z :=
  XY.Near.range (r := 1) (by simpa only [Int.cast_one] using h)

theorem sumZ_holds {n : ℕ} {f : ℕ → CQI} {g : Fin n → ℂ}
    (h : ∀ i, (f i.val).Holds (g i)) : (sumZ f n).Holds (∑ i, g i) := by
  have he (k : ℕ) : sumZ f k = ⟨QI.sumN (fun i => (f i).re) k,
      QI.sumN (fun i => (f i).im) k⟩ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [sumZ, ih]; rfl
  rw [he, CQI.Holds, Complex.re_sum, Complex.im_sum]
  exact ⟨QI.holds_sumN (fun i => (h i).1), QI.holds_sumN (fun i => (h i).2)⟩

end Erdos1045.Filters.ChordFourth
