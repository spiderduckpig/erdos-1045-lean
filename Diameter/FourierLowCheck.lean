module

public import Diameter.ConvexLowData
public import Diameter.FourierHeight
public import Diameter.FourierRadius
public import Diameter.SecantRectangleCheck
import Diameter.BuildGroup0378

/-!
# Rectangle tests for the short cone chains

Split dimensions are doubled before lookup. The mass of a layer, the
entropy radius and the objective retain the original order.
-/

@[expose] public section

namespace Erdos1045.Cone.Low.Rect

open Spectral.Prices

def twice (p : Split) : Split := (2*p.1, 2*p.2.1, p.2.2)

def costs (w : DualInput) (n k : ℕ) : Acc :=
  accumulate (2*n) (2*k) (w.splits.map twice)

def angular (w : DualInput) (n k : ℕ) : Fixed :=
  let a := costs w n k
  narrow (Ticks.exactNat (n * (edgeNum w k * den + a.plus)))
    ((Ticks.exactNat (logNum w n k + n * lastNum w n k * den)).add (a.angular.scale n))
    (n * 10^21)

def entropy (w : DualInput) (n k : ℕ) (b : Bool) : Fixed :=
  let a := costs w n k
  narrow (Ticks.exactNat (logNum w n k))
    ((Ticks.exactNat (targetNum k b)).add (a.entropy.scale n)) (n * 10^21)

def radiusBox (n k u : ℕ) : Ticks :=
  if u = 0 then diameter (2*n) (2*k)
  else (diameter (2*n) (2*k)).cap (((length k u).mul (s (2*n) 2)).quot (s (2*n) (2*k)))

def radial (n k u : ℕ) : Fixed :=
  let p := radiusBox n k u
  ⟨p.lo,p.hi⟩

def cell (n k u a : ℕ) (w : DualInput) (b : Bool) : Bool :=
  decide (a ≤ 157) &&
  Secant.Rectangle.Check (x w n k).interval (i w n k).interval (angular w n k).interval
    (entropy w n k b).interval (radial n k u).interval (height a).interval

def row (n j : ℕ) (b : Bool) : Bool :=
  let w := input n j b
  (w.splits.map twice).all (splitOK (2*n)) &&
    (List.range (n/2)).all fun k => cell n (k+1) (priorU n j) (ang n j (k+1)) w b

def check (n : ℕ) : Bool :=
  (List.range (stages n)).all fun j => row n j false && row n j true

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem check12 : check 12 = true := by decide +kernel

theorem check14 : check 14 = true := by decide +kernel

end Erdos1045.Cone.Low.Rect
