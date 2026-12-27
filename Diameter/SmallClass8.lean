module

public import Diameter.SmallMotion
public import Diameter.SmallEight
import Diameter.BuildGroup0440

@[expose] public section

namespace Erdos1045

open Stationary Stationary.Order8

theorem optimal_eight_iff (z : Fin 8 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 8), Word.Motion (z ∘ e) (points root) :=
  Small.classification (m := 4) optimal_eight matched_eight z

theorem graph_eight {z : Fin 8 → ℂ} (hz : Optimal z) :
    Word.ThreeLeaf z 1 3 1 :=
  Small.Matches.graph (m := 4) (by decide) (matched_eight hz) canonical

end Erdos1045
