module

public import Diameter.SmallSymmetry10
public import Diameter.SmallClass10
import Diameter.BuildGroup0441

@[expose] public section

namespace Erdos1045

open Stationary Stationary.Order10

theorem description_ten : Word.Description (m := 5) (points root) :=
  Small.checked10.description

theorem symmetry_count_ten :
    Nat.card {p : Equiv.Perm (Fin 10) // Word.SameDistances (points root) (points root ∘ p)} = 2 :=
  Small.checked10.symmetry_count

end Erdos1045
