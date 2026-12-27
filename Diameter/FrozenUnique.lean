module

public import Diameter.Defs
public import Diameter.FrozenLarge
public import Diameter.FrozenRigidity
import Diameter.BuildAfterSecantDispatch

@[expose] public section

namespace Erdos1045.Frozen

variable {m : ℕ} [NeZero m] {s : Fin (2*m) → Bool} {x y : Fin (2*m) → ℂ}

/-- Rigidity of ordered and normalized maximizing realizations of a fixed word. -/
theorem unique_word (hn : 128 ≤ 2*m) (hx : Optimal x) (hrx : Word.Realization s x)
    (hy : Optimal y) (hry : Word.Realization s y) : x = y :=
  chart_unique hn hx hrx hy hry (chart_large hn hrx.order hx hrx.gauge)
    (chart_large hn hry.order hy hry.gauge)

/-- Uniqueness of the maximizing realization of the canonical balanced contact word. -/
theorem unique_large (hn : 128 ≤ 2*m) (hx : Optimal x)
    (hrx : Word.Realization (Word.canonical m) x) (hy : Optimal y)
    (hry : Word.Realization (Word.canonical m) y) : x = y :=
  unique_word hn hx hrx hy hry

end Erdos1045.Frozen
