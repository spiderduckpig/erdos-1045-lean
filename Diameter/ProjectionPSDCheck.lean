module

public import Diameter.IntervalPlain
public import Diameter.RegularGridData
public import Diameter.GraphConstantsData

/-!
# Integer matrix tests for the finite cone inequalities

Grid entries have scale 10^24 and the weights have scale 10^13.
Each matrix entry therefore has scale 10^61. The comparison below
reserves 10^53 integer units for its total approximation error.
-/

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

open RegularGrid

def all (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => all f k && f (k+1)

def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => total f k + f (k+1)

abbrev Triple := ℕ × ℕ × ℕ

def vTick (b : Triple) : ℤ :=
  ((b.2.2:ℤ) * (1000 - (b.2.1:ℤ))) / 1000

def sTick (n h : ℕ) (b : Triple) : ℤ :=
  ((b.2.2:ℤ) * constants2Num n * h * ((n:ℤ)-h) * 10^6) /
    (4 * (b.2.1:ℤ) * (1000-(b.1:ℤ)) * (n:ℤ)^3 * 10^24)

def vTotal (w : DualInput) : ℤ := (w.boxes.map vTick).sum

def sTotal (n h : ℕ) (w : DualInput) : ℤ :=
  if h % 2 = 0 then (w.boxes.map (sTick n h)).sum else 0

def gammaTick (n h : ℕ) : ℤ := if h % 2 = 0 then 0 else G n h

def headTick (h : ℕ) (w : DualInput) : ℤ :=
  if h = 2 then w.proj * (5 * 10^47 : ℤ) else 0

def diagTick (n h : ℕ) (X Y : ℕ → ℤ) (w : DualInput) : ℤ :=
  headTick h w + (w.radial h:ℤ) * (X (n/2))^2 - sTotal n h w * (Y (n/2))^2 -
    total (fun k => w.xiX k * (X k)^2 + w.xiI k * (Y k)^2) (n/2)

def middleTick (n h : ℕ) (w : DualInput) : ℤ :=
  -2 * headTick h w + 2 * ((w.radial h:ℤ) - sTotal n h w) * A n h (n/2) * B n h (n/2) -
    total (fun k => 2 * (w.xiX k + w.xiI k) * A n h k * B n h k) (n/2)

def compareRow (n h : ℕ) (p q r : ℤ) : Bool :=
  let E : ℤ := 10^53
  if h = 1 then decide (3*E ≤ p+q+r) else
    decide (E ≤ p) && decide (E ≤ r) &&
      (decide (2*h = n) || decide ((q.natAbs + E : ℤ)^2 ≤ 4*(p-E)*(r-E)))

def bounded (v : ℤ) : Bool := decide (v.natAbs ≤ 10^22)
def small (v : ℤ) : Bool := decide (v.natAbs ≤ 3 * 10^24)

def checkRow (n h : ℕ) (w : DualInput) : Bool :=
  bounded (sTotal n h w) &&
    compareRow n h (diagTick n h (A n h) (B n h) w) (middleTick n h w)
      (diagTick n h (B n h) (A n h) w + vTotal w * gammaTick n h * 10^24)

def checkGrid (n : ℕ) : Bool :=
  all (fun h => small (G n h) &&
    all (fun k => small (A n h k) && small (B n h k)) (n/2)) (n/2)

def checkInput (n : ℕ) (w : DualInput) : Bool :=
  decide (w.boxes.length ≤ 3) && bounded (vTotal w) &&
    w.boxes.all (fun b => decide (b.1 < 1000) && decide (0 < b.2.1)) &&
    all (fun k => bounded (w.xiX k) && bounded (w.xiI k) && bounded (w.radial k)) (n/2) &&
    all (fun h => checkRow n h w) (n/2)

def check (n : ℕ) : Bool :=
  checkGrid n && all (fun j => checkInput n (input n (j-1) false) &&
    checkInput n (input n (j-1) true)) (stages n)

end Erdos1045.Cone.Plain.PSD
