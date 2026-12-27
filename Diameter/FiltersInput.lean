module

public import Diameter.FiltersWord
public import Diameter.TailMean
public import Diameter.TailHarmonic
import Diameter.BuildGroup0175

@[expose] public section

namespace Erdos1045.Filters

structure Sample where
  x : ℕ
  g : ℕ
  d : ℕ
  diff : Bool
  p : ℕ
  v : ℕ

namespace Sample

noncomputable def potential {n : ℕ} (s : Fin n → Bool) (i : Fin n) : ℝ :=
  (if s i then (1:ℝ) else -1) * Box.T (Box.field s) i

def PV (m : ℕ) [NeZero m] (a : Sample) : Prop :=
  2 * ‖Tail.first (Box.field (word m a.x))‖ ^ 2 ≤ ((a.p:ℝ) / 10000000)^2 ∧
  Box.score (word m a.x) ≤ (a.v:ℝ) / 10000000

def TD (m : ℕ) [NeZero m] (a : Sample) : Prop :=
  let s := word m a.x
  let H := potential s
  (∀ i, |Box.T (Box.field s) i| ≤ (a.g:ℝ) / 10000000) ∧
  (if a.diff then Tail.mean (fun i => (H (i+1) - H i)^2)
    else Tail.mean (fun i => H i ^ 2) - (Tail.mean H)^2) ≤ ((a.d:ℝ) / 10000000)^2

end Sample

end Erdos1045.Filters
