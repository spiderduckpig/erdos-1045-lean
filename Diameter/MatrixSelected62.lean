module

public import Diameter.SecantWon62
public import Diameter.SecantRows

/-!
# Stationary matrix and comparison at order 62
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Root62

open Stationary.Order62
open Secant.Order62 (priceL priceK tau delta)

theorem root_negative :
    NegDef (Secant.winningMatrix (Word.canonical 31) root
      (priceL 1047552) (priceK 1047552) tau delta 0.02 0.10) :=
  negative root_mem

theorem accepted :
    Secant.Replay.Accepted (Stationary.Proposal.choose 31 (by decide) (by decide)) := by
  refine ⟨reference, rfl, ?_⟩
  exact ⟨priceL 1047552, priceK 1047552, Secant.Order62.root_winner⟩

end Erdos1045.SecantMatrix.Root62
