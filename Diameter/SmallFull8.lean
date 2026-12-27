module

public import Diameter.SmallSymmetry8
public import Diameter.SmallClass8

@[expose] public section

namespace Erdos1045

open Stationary Stationary.Order8

theorem description_eight : Word.Description (m := 4) (points root) :=
  Small.checked8.description

theorem symmetry_count_eight :
    Nat.card {p : Equiv.Perm (Fin 8) // Word.SameDistances (points root) (points root ∘ p)} = 2 :=
  Small.checked8.symmetry_count

end Erdos1045
