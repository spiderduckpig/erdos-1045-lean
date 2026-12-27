module

public import Diameter.SmallMotion
public import Diameter.SmallFourteen

@[expose] public section

namespace Erdos1045

open Stationary Stationary.Order14

theorem optimal_fourteen_iff (z : Fin 14 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 14), Word.Motion (z ∘ e) (points root) :=
  Small.classification (m := 7) optimal_fourteen matched_fourteen z

theorem graph_fourteen {z : Fin 14 → ℂ} (hz : Optimal z) :
    Word.ThreeLeaf z 3 5 3 :=
  Small.Matches.graph (m := 7) (by decide) (matched_fourteen hz) canonical

end Erdos1045
