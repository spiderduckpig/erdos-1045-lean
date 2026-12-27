module

public import Diameter.MatrixDigits
public import Diameter.ProjectionDirect
public import Diameter.SecantFamily
import Diameter.BuildAfterSecantTicks42

@[expose] public section

namespace Erdos1045.SecantMatrix.Balanced

open Enclosure Fixed

/-- Primitive data used to bound a stationary matrix on its whole box. -/
structure Input (m : ℕ) where
  F : FrameData
  center : Stationary.Grid.Input (2*m)
  family : Secant.Price.Family (2*m)
  code : ℕ
  tau : ℚ
  delta : ℚ

variable {m : ℕ} [NeZero m]

def Input.pairs (X : Input m) : Digits.Input (2*m) where
  z := X.family.Z X.code
  l := X.family.l X.code
  k := X.family.k X.code

def Input.sector (X : Input m) : SectorBoxes m :=
  X.F.sector (Regular.coefficients (Word.canonical m) 40 X.tau X.delta 0.02 0.10)

def Input.Ready (X : Input m) : Prop :=
  X.family.checkRoot X.code X.center = true ∧ X.pairs.Safe ∧
    (Regular.parameters m 40 X.tau X.delta 0.02 0.10).Safe m 40

instance (X : Input m) : Decidable X.Ready := by unfold Input.Ready; infer_instance

def Input.edge (X : Input m) (i : Fin (2*m)) : FTable (Coord (2*m)) :=
  let e := Word.endpoints (Word.canonical m) i
  let c := (Stationary.Grid.weightBox X.center i).scale (1/4)
  pairFixed e.1 e.2 c (QI.point 0) c

def Input.contact (X : Input m) (p q : Coord (2*m)) : Ball :=
  if p.2 = q.2 then sum (Sparse.edges p.1) (fun i => X.edge i p q) else 0

def Input.main (X : Input m) : FTable (Coord (2*m)) :=
  Sparse.pairSum Prod.fst (Digits.logTerm X.pairs) - X.contact

def Input.correction (X : Input m) : FTable (Coord (2*m)) :=
  Direct.base X.sector (Direct.frame X.F m) (Word.canonical m)

def Input.entries (X : Input m) : FTable (Coord (2*m)) := X.main + X.correction

def Input.test (X : Input m) : Bool :=
  Automatic.test (2*(2*m)) (plain X.entries)

variable {X : Input m} {y : Stationary.State (2*m)}

omit [NeZero m] in
theorem prices (hr : X.Ready)
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode X.center) Stationary.radius) :
    X.pairs.Covers (Stationary.points y) (X.family.L X.code) (X.family.K X.code) := by
  apply Digits.covers hr.2.1
  · intro i
    have ht := Secant.Price.withinVertex_sound
      (List.all_eq_true.mp hr.1 i (List.mem_finRange _)) (Stationary.Grid.holds_vertexBox hy i)
    simpa only [Secant.Price.Family.scale, Nat.cast_ofNat, Input.pairs] using ht
  · intro i j
    simp only [Secant.Price.Family.L, Secant.Price.Family.l, Input.pairs, Rat.cast_div,
      Rat.cast_ofNat, Rat.cast_natCast, Int.cast_natCast]
  · intro i j
    simp only [Secant.Price.Family.K, Secant.Price.Family.k, Input.pairs, Rat.cast_div,
      Rat.cast_ofNat, Rat.cast_natCast, Int.cast_natCast]

theorem edge_holds
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode X.center) Stationary.radius)
    (i : Fin (2*m)) :
    Valid (X.edge i) (contactBlock (Word.endpoints (Word.canonical m)) (Stationary.weights y) i) :=
  valid_pair _ _ (holds_quarter (Stationary.Grid.holds_weightBox hy i)) point_zero
    (holds_quarter (Stationary.Grid.holds_weightBox hy i))

theorem valid_main (hr : X.Ready)
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode X.center) Stationary.radius) :
    Valid X.main (homMatrix (Stationary.points y) (X.family.L X.code) (X.family.K X.code)
      (Word.endpoints (Word.canonical m)) (Stationary.weights y)) := by
  apply Valid.sub
  · exact Sparse.valid_pairSum (fun _ _ hji => Digits.valid_log (prices hr hy) hji)
      (fun _ _ _ _ _ hne => Sparse.pair_incident hne)
  · rintro ⟨p,b⟩ ⟨q,c⟩
    rw [Input.contact, Finset.sum_apply, Finset.sum_apply]
    split
    · exact Sparse.holds_subset (fun i => edge_holds hy i (p,b) (q,c))
        (fun i hi => Sparse.edge_mem (Sparse.pair_incident hi).1)
    · next h =>
      cases b <;> cases c <;> first | exact (h rfl).elim |
        simp [contactBlock, pair_apply, select, zero]

theorem sector_holds (hf : X.F.Good m 40) (hr : X.Ready) :
    X.sector.Holds (Secant.data (Word.canonical m) X.tau X.delta 0.02
      (Secant.epsilon m) (Secant.cosine m) 0.10) := by
  have h := Regular.coefficients_hold (Word.canonical m) 40 X.tau X.delta 0.02 0.10 hr.2.2
  rw [show ((0.02 : ℚ) : ℝ) = 0.02 by norm_num, show ((0.10 : ℚ) : ℝ) = 0.10 by norm_num] at h
  exact hf.sector h

theorem valid_entries (hf : X.F.Good m 40) (hr : X.Ready)
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode X.center) Stationary.radius) :
    Valid X.entries (Secant.winningMatrix (Word.canonical m) y (X.family.L X.code)
      (X.family.K X.code) X.tau X.delta 0.02 0.10) := by
  rw [Secant.winningMatrix, Sym.stationary_eq, add_sub_assoc]
  have hV := Direct.frame_holds hf
  have hU := Sparse.supported (m := m) Secant.grid Secant.mid (Secant.epsilon m)
  exact (valid_main hr hy).add
    ((Direct.valid_correction (Word.canonical m) (sector_holds hf hr) hV (fun _ => rfl) hU).sub
      (Direct.valid_gauge (Direct.valid_trans false) (Direct.valid_trans true) hV.T hU.T))

theorem negative (hn : 2*(2*m) ≤ 256) (hf : X.F.Good m 40) (hr : X.Ready)
    (ht : X.test = true)
    (hy : y ∈ Metric.closedBall (Stationary.Grid.decode X.center) Stationary.radius) :
    NegDef (Secant.winningMatrix (Word.canonical m) y (X.family.L X.code)
      (X.family.K X.code) X.tau X.delta 0.02 0.10) :=
  Automatic.stationary hn (symmetrize_symm _) (valid_entries hf hr hy) ht

end Erdos1045.SecantMatrix.Balanced
