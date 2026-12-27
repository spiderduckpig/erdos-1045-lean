module

public import Diameter.Defs
public import Diameter.RegularGridData
public import Diameter.IntervalPi
public import Diameter.IntervalFinite
import Diameter.BuildAfterTailCross

/-!
# Tests for the fixed-point chord and price data

Each sine is checked at its original angle. The cosine is the sine at
the complementary index. For the logarithmic price inequality the
exponential is evaluated at an upper bound of the required quotient.
-/

@[expose] public section

namespace Erdos1045.RegularGrid

def piBox : QI :=
  ⟨31415926535897932384626433832795028841971693993 / 10^46,
   31415926535897932384626433832795028841971693994 / 10^46⟩

def arc (n k : ℕ) : QI := piBox.scale (k / (n : ℚ))

def rawBox (n k : ℕ) : QI :=
  ⟨(raw n k : ℚ)/W, ((raw n k : ℚ)+3)/W⟩

def qPrice (n k : ℕ) : ℚ := (M n k : ℚ)/D

def expArg (n k : ℕ) : ℚ :=
  (rawBox n k).hi * (arc n (n/2-k)).hi / qPrice n k

def expDepth (n k : ℕ) : ℕ :=
  if 16*k < n then 55 else if 4*k < n then 41 else 32

def sineTest (n k : ℕ) : Bool :=
  let b := (arc n k).sin 48
  decide ((rawBox n k).lo ≤ b.lo ∧ b.hi ≤ (rawBox n k).hi)

def priceTest (n k : ℕ) : Bool :=
  let s := (rawBox n k).hi
  let c := (rawBox n (n/2-k)).lo
  let q := qPrice n k
  let t := QI.point (expArg n k)
  let d := expDepth n k
  decide (0 < q ∧ s^2 ≤ q*c ∧ t.ExpOK d ∧ (t.exp d).hi * q ≤ q + c)

def correct (n : ℕ) : Bool :=
  decide (raw n 0 = 0 ∧ raw n (n/2) = W) &&
  QI.allN (fun i => sineTest n (i+1) && priceTest n (i+1)) (n/2-1)

end Erdos1045.RegularGrid
