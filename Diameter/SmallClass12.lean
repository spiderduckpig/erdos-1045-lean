module

public import Diameter.SmallMotion
public import Diameter.SmallTwelve

@[expose] public section

namespace Erdos1045

open Stationary Stationary.Order12

theorem optimal_twelve_iff (z : Fin 12 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 12), Word.Motion (z ∘ e) (points root) :=
  Small.classification (m := 6) optimal_twelve matched_twelve z

theorem graph_twelve {z : Fin 12 → ℂ} (hz : Optimal z) :
    Word.ThreeLeaf z 3 3 3 :=
  Small.Matches.graph (m := 6) (by decide) (matched_twelve hz) canonical

end Erdos1045
