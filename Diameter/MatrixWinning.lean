module

public import Diameter.MatrixDirect
public import Diameter.StationaryBoxes
import Diameter.BuildAfterSecantTicks78

@[expose] public section

namespace Erdos1045.SecantMatrix

open Enclosure

/-- Primitive data for the homogeneous comparison on an entire
stationary isolating ball. -/
structure Winning (m : ℕ) where
  frame : FrameData
  center : Stationary.Grid.Input (2*m)
  tau : ℚ
  delta : ℚ
  L : Fin (2*m) → Fin (2*m) → ℚ
  K : Fin (2*m) → Fin (2*m) → ℚ
  grid : ℕ → ℕ → ℤ

namespace Winning

variable {m : ℕ} [NeZero m]

def pairs (X : Winning m) : PairData (2*m) (Fin (2*m)) where
  z := Stationary.Grid.vertexBox X.center
  L i j := QI.point (X.L i j)
  K i j := QI.point (X.K i j)
  lam := Stationary.Grid.weightBox X.center

def sector (X : Winning m) : SectorBoxes m :=
  X.frame.sector (Regular.coefficients (Word.canonical m) 40 X.tau X.delta 0.02 0.10)

def Ready (X : Winning m) : Prop :=
  X.pairs.Separated ∧ Fixed.Fast.Safe X.pairs ∧
    (Regular.parameters m 40 X.tau X.delta 0.02 0.10).Safe m 40

instance (X : Winning m) : Decidable X.Ready := by unfold Ready; infer_instance

def entries (X : Winning m) : Fixed.FTable (Coord (2*m)) :=
  Fixed.Direct.stationary X.pairs (Word.canonical m) X.sector (Fixed.Direct.frame X.frame m)

def scan (X : Winning m) (a b : ℕ) : Bool :=
  Fixed.scan (Fixed.plain X.entries) X.grid a b

variable {X : Winning m}

theorem join {a b c : ℕ} (h₁ : X.scan a b = true) (h₂ : X.scan (a+b) c = true) :
    X.scan a (b+c) = true := Fixed.scan_join h₁ h₂

theorem sector_holds (hf : X.frame.Good m 40) (hr : X.Ready) :
    X.sector.Holds (Secant.data (Word.canonical m) X.tau X.delta 0.02
      (Secant.epsilon m) (Secant.cosine m) 0.10) := by
  have h := Regular.coefficients_hold (Word.canonical m) 40 X.tau X.delta 0.02 0.10 hr.2.2
  rw [show ((0.02 : ℚ) : ℝ) = 0.02 by norm_num, show ((0.10 : ℚ) : ℝ) = 0.10 by norm_num] at h
  exact hf.sector h

theorem negative {y : Stationary.State (2*m)}
    (hC : VerifiedGrid (2*(2*m)) X.grid) (hf : X.frame.Good m 40) (hr : X.Ready)
    (hx : y ∈ Metric.closedBall (Stationary.Grid.decode X.center) Stationary.radius)
    (h : X.scan 0 (2*(2*m)) = true) :
    NegDef (Secant.winningMatrix (Word.canonical m) y (fun i j => X.L i j)
      (fun i j => X.K i j) X.tau X.delta 0.02 0.10) := by
  have hB : X.pairs.Holds (Stationary.points y) (fun i j => X.L i j) (fun i j => X.K i j)
      (Stationary.weights y) :=
    ⟨Stationary.Grid.holds_vertexBox hx, fun _ _ _ => QI.holds_point _,
      fun _ _ _ => QI.holds_point _, Stationary.Grid.holds_weightBox hx, hr.1⟩
  exact Fixed.Direct.stationary_negative hC (Word.canonical m) hB hr.2.1
    (sector_holds hf hr) (fun _ => rfl) (Fixed.Direct.frame_holds hf)
    (Fixed.Sparse.supported _ _ _) h

end Winning

end Erdos1045.SecantMatrix
