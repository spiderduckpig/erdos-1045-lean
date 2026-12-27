module

public import Diameter.SecantWon106
public import Diameter.SecantRows

/-!
# Stationary matrix and comparison at order 106
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Root106

open Stationary.Order106
open Secant.Order106 (priceL priceK tau delta)

theorem root_negative :
    NegDef (Secant.winningMatrix (Word.canonical 53) root
      (priceL 34359476224) (priceK 34359476224) tau delta 0.02 0.10) :=
  negative root_mem

theorem accepted :
    Secant.Replay.Accepted (Stationary.Proposal.choose 53 (by decide) (by decide)) := by
  refine ⟨reference, rfl, ?_⟩
  exact ⟨priceL 34359476224, priceK 34359476224, Secant.Order106.root_winner⟩

end Erdos1045.SecantMatrix.Root106
