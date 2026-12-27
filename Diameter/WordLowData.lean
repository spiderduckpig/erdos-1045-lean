module

public import Diameter.IntervalTurn
import Diameter.BuildAfterSecantJointLinear

/-!
# Chord and rotation parameters at orders twelve and fourteen
-/

@[expose] public section

namespace Erdos1045.Word.Low

def row (n : ℕ) : GridAngle.Row :=
  if n = 12 then ⟨2000/10000, 1484/10000, 549/1000, 1648/1000, 131/1000, 170/1000⟩
  else ⟨2362/10000, 1362/10000, 564/1000, 1617/1000, 131/1000, 140/1000⟩

def angle (n k : ℕ) : ℚ :=
  let ticks : List ℕ := if n = 12 then [0, 325, 610, 490, 420, 390, 131]
    else [0, 295, 620, 490, 430, 390, 370, 131]
  (ticks.getD k 0 : ℚ) / 1000

def length (n k : ℕ) : ℚ :=
  let ticks : List ℕ := if n = 12 then [0, 170, 152, 142, 116, 104, 100]
    else [0, 166, 148, 145, 128, 112, 103, 100]
  (ticks.getD k 0 : ℚ) / 100

end Erdos1045.Word.Low
