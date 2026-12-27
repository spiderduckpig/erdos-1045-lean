module

public import Diameter.SmallMotion
public import Diameter.SmallTen

@[expose] public section

namespace Erdos1045

open Stationary Stationary.Order10

theorem optimal_ten_iff (z : Fin 10 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 10), Word.Motion (z ∘ e) (points root) :=
  Small.classification (m := 5) optimal_ten matched_ten z

theorem graph_ten {z : Fin 10 → ℂ} (hz : Optimal z) :
    Word.ThreeLeaf z 3 1 3 :=
  Small.Matches.graph (m := 5) (by decide) (matched_ten hz) canonical

end Erdos1045
