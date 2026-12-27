module

public import Diameter.Defs
public import Diameter.IntervalPotentialGrid
import Diameter.BuildAfterIntervalPotentialValue

@[expose] public section

namespace Erdos1045.Filters.Potential

open Grid SecantMatrix

def pos (m i : ℕ) : ℕ := if i+1=m then 0 else i+1

def point (m : ℕ) (v : ℕ → ℤ) (b : Bool) (i : ℕ) : ℤ :=
  if b then (m:ℤ) * (|v (pos m i) - v i| + (m:ℤ)*400)
  else |(m:ℤ)*v i - sumZ v m| + (m:ℤ)*(m*200)

def squares (m : ℕ) (v : ℕ → ℤ) (b : Bool) : ℤ :=
  sumZ (fun i => let u := point m v b i; u * u) m

def test (m : ℕ) (t : Tables) (a : Sample) : Bool :=
  let v := value m t a.x
  let s := floorScale m
  let d := (m:ℤ) * s * a.d
  (allRows (fun i => decide ((|v i| + (m:ℤ)*200) * 10000000 ≤ s * a.g)) m) &&
    decide (squares m v a.diff * 100000000000000 ≤ (m:ℤ) * (d * d))

end Erdos1045.Filters.Potential
