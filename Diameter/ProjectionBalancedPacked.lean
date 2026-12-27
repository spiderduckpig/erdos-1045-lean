module

public import Diameter.ProjectionDense
public import Diameter.MatrixBalancedFast
import Diameter.BuildAfterBoxCycle

@[expose] public section

namespace Erdos1045.SecantMatrix.Balanced

open Fixed Enclosure

variable {m : ℕ} [NeZero m]

def Input.Mild (X : Input m) : Prop :=
  Direct.Mild X.F.W X.sector (Direct.frame X.F m)

instance (X : Input m) : Decidable X.Mild := by unfold Input.Mild; infer_instance

def Input.packedEntries (X : Input m) : FTable (Coord (2*m)) :=
  X.fastMain + Direct.packedSector X.F.W X.sector (Direct.frame X.F m) (Word.canonical m)

variable {X : Input m} {y : Stationary.State (2*m)}

theorem packed_valid (hf : X.F.Good m 40) (hr : X.Ready) (hm : X.Mild)
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode X.center) Stationary.radius) :
    Valid X.packedEntries (Secant.winningMatrix (Word.canonical m) y (X.family.L X.code)
      (X.family.K X.code) X.tau X.delta 0.02 0.10) := by
  rw [Secant.winningMatrix, Sym.stationary_eq, add_sub_assoc]
  exact (valid_fastMain hr hy).add
    (Direct.valid_packedSector (Word.canonical m) (sector_holds hf hr) (Direct.frame_holds hf)
      (fun _ => rfl) (Sparse.supported _ _ _) rfl hm)

theorem packed_negative {C : ℕ → ℕ → ℤ} (hC : VerifiedGrid (2*(2*m)) C)
    (hf : X.F.Good m 40) (hr : X.Ready) (hm : X.Mild)
    (ht : scan (plain X.packedEntries) C 0 (2*(2*m)) = true)
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode X.center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical m) y (X.family.L X.code)
      (X.family.K X.code) X.tau X.delta 0.02 0.10) := by
  apply hC.negative (e := order (2*m)) (symmetrize_symm _)
  exact (packed_valid hf hr hm hy).plain_onGrid ht

end Erdos1045.SecantMatrix.Balanced
