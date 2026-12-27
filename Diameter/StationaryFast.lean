module

public import Diameter.StationaryTight
public import Diameter.StationaryChunks

/-! # Short-circuit checks at a stationary grid center -/

@[expose] public section

namespace Erdos1045.Stationary.Grid

variable {n : ℕ} {Y : Input n} {e : Edges n} {F : Input n → Input n}

def fastSlack (e : Edges n) (Y : Input n) : Bool :=
  onFin fun i => onFin fun j =>
    decide (10^24 * denom Y i j ≤ 1999999999999^2 * S^2) || isContact e i j

theorem fastSlack_sound (h : fastSlack e Y = true) : checkSlack e Y = true := by
  apply onFin_complete
  intro i
  apply onFin_complete
  intro j
  rw [Bool.or_comm]
  exact onFin_sound (onFin_sound h i) j

theorem center_of_sharp (h : checkSharp F Y = true) : checkCenter F Y = true := by
  apply onIdx_complete
  intro i
  apply decide_eq_true
  exact (of_decide_eq_true (onIdx_sound h i) : |F Y i| ≤ 10^54).trans (by norm_num)

end Erdos1045.Stationary.Grid
