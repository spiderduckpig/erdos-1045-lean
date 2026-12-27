module

public import Diameter.MatrixBalancedSparse
public import Diameter.ProjectionBalanced

@[expose] public section

namespace Erdos1045.SecantMatrix.Balanced

open Fixed Enclosure

variable {m : ℕ} [NeZero m]

def Input.fastEntries (X : Input m) : FTable (Coord (2*m)) :=
  X.fastMain + Direct.accel X.sector (Direct.frame X.F m) (Word.canonical m)

def Input.fastTest (X : Input m) : Bool :=
  Automatic.test (2*(2*m)) (plain X.fastEntries)

variable {X : Input m} {y : Stationary.State (2*m)}

theorem fast_valid (hf : X.F.Good m 40) (hr : X.Ready)
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode X.center) Stationary.radius) :
    Valid X.fastEntries (Secant.winningMatrix (Word.canonical m) y (X.family.L X.code)
      (X.family.K X.code) X.tau X.delta 0.02 0.10) := by
  rw [Secant.winningMatrix, Sym.stationary_eq, add_sub_assoc]
  exact (valid_fastMain hr hy).add
    (Direct.valid_accel (Word.canonical m) (sector_holds hf hr) (Direct.frame_holds hf)
      (fun _ => rfl) (Sparse.supported _ _ _))

theorem fast_negative (hn : 2*(2*m) ≤ 256) (hf : X.F.Good m 40) (hr : X.Ready)
    (ht : X.fastTest = true)
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode X.center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical m) y (X.family.L X.code)
      (X.family.K X.code) X.tau X.delta 0.02 0.10) :=
  Automatic.stationary hn (symmetrize_symm _) (fast_valid hf hr hy) ht

theorem scan_negative {C : ℕ → ℕ → ℤ} (hC : VerifiedGrid (2*(2*m)) C)
    (hf : X.F.Good m 40) (hr : X.Ready)
    (ht : scan (plain X.fastEntries) C 0 (2*(2*m)) = true)
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode X.center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical m) y (X.family.L X.code)
      (X.family.K X.code) X.tau X.delta 0.02 0.10) := by
  apply hC.negative (e := order (2*m)) (symmetrize_symm _)
  exact (fast_valid hf hr hy).plain_onGrid ht

end Erdos1045.SecantMatrix.Balanced
