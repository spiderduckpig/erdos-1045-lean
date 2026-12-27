module

public import Diameter.MatrixBalancedFast
import Diameter.BuildAfterSecantJointBound

@[expose] public section

namespace Erdos1045.SecantMatrix.Balanced.Input

open Fixed Enclosure

variable {m : ℕ} [NeZero m]

def certify (X : Input m) (C : ℕ → ℕ → ℤ) : Bool :=
  decide (X.F.Good m 40) && decide X.Ready &&
    Cholesky.Slim.test (2*(2*m)) C &&
    scan (plain X.fastEntries) C 0 (2*(2*m))

theorem negative_of_certify {X : Input m} {C : ℕ → ℕ → ℤ}
    {y : Stationary.State (2*m)} (hn : 2*(2*m) ≤ 256)
    (h : X.certify C = true)
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode X.center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical m) y (X.family.L X.code)
      (X.family.K X.code) X.tau X.delta 0.02 0.10) := by
  simp only [certify, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf, hr⟩, hc⟩, hs⟩ := h
  exact scan_negative (X := X) (Cholesky.Slim.verified hn hc) hf hr hs hy

end Erdos1045.SecantMatrix.Balanced.Input
