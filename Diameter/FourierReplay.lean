module

public import Diameter.FourierHeight
public import Diameter.FourierRadius
public import Diameter.IntervalPlain
public import Diameter.SecantRectangleCheck
import Diameter.BuildAfterProjectionPSDSound

/-!
# Finite replay of the rectangle inequalities at each dual step
-/

@[expose] public section

namespace Erdos1045.Spectral.Prices

open Cone

def cell (n k u b : ℕ) (w : DualInput) (isU : Bool) : Bool :=
  decide (b ≤ 157) &&
  Secant.Rectangle.Check (x w n k).interval (i w n k).interval (e w n k).interval
    (t w n k isU).interval (radius n k u).interval (height b).interval

def cells (n j : ℕ) (isU : Bool) : ℕ → Bool
  | 0 => true
  | k+1 =>
    cell n (k+1) (Plain.prev n j true) (Plain.angle n j (k+1)) (Plain.input n j isU) isU &&
      cells n j isU k

def step (n j : ℕ) (isU : Bool) : Bool :=
  (Plain.input n j isU).splits.all (splitOK n) && cells n j isU (n/2)

def steps (n : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => step n j false && step n j true && steps n j

def replay (n : ℕ) := steps n (Plain.stages n)

end Erdos1045.Spectral.Prices
