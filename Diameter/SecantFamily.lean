module

public import Diameter.Defs
public import Diameter.SecantPriceTable
public import Diameter.SecantLift
public import Diameter.StationaryBoxes
public import Diameter.IntervalLayers
import Diameter.BuildAfterStationaryGrid26

/-!
# A common scalar certificate for the regular layers and a finite family of references

The angle and length caps are read directly from the localization tables.
Each family needs one trigonometric and one regular-polygon check.
The remaining integer inequalities depend only on the word representative.
-/

@[expose] public section

namespace Erdos1045.Secant.Price

open Stationary GridAngle

structure Family (n : ℕ) where
  W : Fin n → Tick
  Z : ℕ → Fin n → Tick
  cosDigit : ℕ → ℕ
  sinDigit : ℕ → ℕ
  lowDigit : ℕ → Fin n → Fin n → ℕ
  highDigit : ℕ → Fin n → Fin n → ℕ

namespace Family

def scale : ℕ := 10000000000000000000

variable {n : ℕ} (f : Family n)

def layer (i j : Fin n) := min (i.val - j.val) (n - (i.val - j.val))

noncomputable def B (i j : Fin n) : ℝ := angleCap n (layer i j)
noncomputable def U (i j : Fin n) : ℝ := radiusCap n (layer i j)
noncomputable def L (code : ℕ) (i j : Fin n) : ℝ :=
  ((f.lowDigit code i j : ℚ) / 1000000000000000 : ℚ)
noncomputable def K (code : ℕ) (i j : Fin n) : ℝ :=
  ((f.highDigit code i j : ℚ) / 1000000000000000 : ℚ)

def c (i j : Fin n) : ℤ := f.cosDigit (layer i j - 1)
def s (i j : Fin n) : ℤ := f.sinDigit (layer i j - 1)
def r (i j : Fin n) : ℤ := digit (radiusPack n) (layer i j)
def l (code : ℕ) (i j : Fin n) : ℤ := f.lowDigit code i j
def k (code : ℕ) (i j : Fin n) : ℤ := f.highDigit code i j

def checkPrices (code : ℕ) : Bool :=
  ticksCheck 10000000000000000 1000000000000000 (f.Z code) f.W
    f.c f.s r (f.l code) (f.k code)

def checkAngles : Bool :=
  (List.range (n / 2)).all fun j ↦
    trigCheck 10000000000000000 (f.cosDigit j) (f.sinDigit j) (angleCap n (j+1)) 32

def checkGrid : Bool :=
  (List.finRange n).all fun i ↦ withinVertex scale (f.W i) (CQI.cisPi (Grid.q i) 48)

def checkRoot (code : ℕ) (y : Grid.Input n) : Bool :=
  (List.finRange n).all fun i ↦ withinVertex scale (f.Z code i) (Grid.vertexBox y i)

def checkBasis : Bool := f.checkAngles && f.checkGrid

variable {f} {code : ℕ}

theorem trig (ha : f.checkAngles = true) (i j : Fin n) (hj : j < i) :
    (angleCap n (layer i j) : ℝ) < Real.pi / 2 ∧
    (f.c i j : ℝ) ≤ ((10000000000000000 : ℤ) : ℝ) * Real.cos (angleCap n (layer i j)) ∧
    ((10000000000000000 : ℤ) : ℝ) * Real.sin (angleCap n (layer i j)) ≤ f.s i j := by
  have hh : 1 ≤ layer i j ∧ layer i j ≤ n / 2 := by unfold layer; omega
  have h := List.all_eq_true.mp ha (layer i j - 1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hh.1] at h
  exact trigCheck_sound (by decide : (0 : ℤ) < 10000000000000000) h

variable [NeZero n]

theorem regular_near (ht : f.checkBasis = true) (i : Fin n) :
    (f.W i).Near (scale * grid i) 1 := by
  rw [grid_eq_regular]
  have hw := ((Bool.and_eq_true _ _).mp ht).2
  exact withinVertex_sound (List.all_eq_true.mp hw i (List.mem_finRange _))
    (Grid.holds_regular i 48)

theorem prices {z : Fin n → ℂ} (ht : f.checkBasis = true) (hp : f.checkPrices code = true)
    (hz : ∀ i, (f.Z code i).Near (scale * z i) 1) :
    PairTests grid z B U (f.L code) (f.K code) := by
  have h := pairTests_of_ticks (p := 10000000000000000) (q := 1000000000000000)
    (c := f.c) (s := f.s) (r := r) (l := f.l code) (k := f.k code)
    (b := fun i j ↦ angleCap n (layer i j)) hp (by decide : 0 < scale)
    (by decide) (by decide) hz (regular_near ht) (trig ((Bool.and_eq_true _ _).mp ht).1)
  have e : (10 : ℚ)^16 = 10000000000000000 := by decide +kernel
  unfold B U L K
  simpa only [radiusCap, e, l, k, r, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_ofNat, Int.cast_natCast, Int.cast_ofNat] using h

theorem injective {z : Fin n → ℂ} (ht : f.checkBasis = true) (hp : f.checkPrices code = true)
    (hz : ∀ i, (f.Z code i).Near (scale * z i) 1) :
    Function.Injective z :=
  injective_of_ticks (p := 10000000000000000) (q := 1000000000000000)
    (c := f.c) (s := f.s) (r := r) (l := f.l code) (k := f.k code)
    hp hz (regular_near ht)

theorem root_prices {y : Grid.Input n} {x : State n}
    (ht : f.checkBasis = true) (hp : f.checkPrices code = true) (hb : f.checkRoot code y = true)
    (hx : x ∈ Metric.closedBall (Grid.decode y) radius) :
    PairTests grid (points x) B U (f.L code) (f.K code) :=
  prices ht hp fun i ↦ withinVertex_sound (List.all_eq_true.mp hb i (List.mem_finRange _))
    (Grid.holds_vertexBox hx i)

end Family

end Erdos1045.Secant.Price
