module

public import Diameter.Defs
public import Diameter.StationaryOutput
public import Diameter.SecantWon102
public import Diameter.SecantReductionCore

/-! # The accepted reference at order 102 -/

@[expose] public section

namespace Erdos1045.Stationary.Order102

open Secant.Order102 (priceL priceK tau delta)

theorem root_negative :
    SecantMatrix.NegDef (Secant.winningMatrix (Word.canonical 51) root
      (priceL 17179738112) (priceK 17179738112) tau delta 0.02 0.10) :=
  SecantMatrix.Root102.negative root_mem

theorem accepted : Secant.Replay.Accepted (Proposal.choose 51 (by decide) (by decide)) :=
  ⟨reference,rfl,priceL 17179738112,priceK 17179738112,Secant.Order102.root_winner⟩

theorem selected_digits :
    ⌊Real.log (Δ (points root) / (102:ℝ)^102) * 10^20⌋₊ = GridTrial.targetNum 102 :=
  reference.log_digits

end Erdos1045.Stationary.Order102
