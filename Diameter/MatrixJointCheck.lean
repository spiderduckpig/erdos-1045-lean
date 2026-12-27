module

public import Diameter.MatrixJointPrices
public import Diameter.MatrixJointUpper
public import Diameter.ProjectionJointReady
public import Diameter.ProjectionPenalty

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint

open Fixed Enclosure

variable {m : ℕ} [NeZero m]

/-- One comparison for the entire family of signs. The two constraint
penalties vanish on the variables used in the comparison. -/
noncomputable def matrix (m : ℕ) [NeZero m] : Mat (Index m) :=
  pairForm m + sector m - penalty m 100 - upper m

theorem matrix_symm (hs : SymU m) : Sym (matrix m) :=
  (((pairMatrix_symm _ _ _ _ _).add (sector_symm m)).sub (penalty_symm m 100)).sub
    (upper_symm hs)

theorem checked_of_negative (h : NegDef (matrix m)) : Secant.Joint.Checked m := by
  intro y x g s hx hstep
  have hq := nonpos h (vector y x g s)
  rw [matrix, quad_minus, quad_minus, quad_plus, penalty_zero 100 y hx hstep,
    sub_zero, quad_upper, pairForm, quad_pairMatrix, quad_sector] at hq
  rw [sub_nonpos] at hq
  simpa only [Secant.Joint.form, add_sub_assoc] using hq

def entries (F : FrameData) (m : ℕ) [NeZero m] : FTable (Index m) :=
  pairFixed F m + sectorFixed F m - penaltyFixed F m 100 - upperFixed m

theorem valid_entries {F : FrameData} (hf : F.Good m 40)
    (hp : PairReady F m) (hr : SectorReady m) : Valid (entries F m) (matrix m) :=
  (((valid_pairFixed hf hp).add (valid_sector hf hr)).sub (valid_penalty hf 100)).sub
    (valid_upper m)

def test (F : FrameData) (m : ℕ) [NeZero m] (C : ℕ → ℕ → ℤ) (start count : ℕ) : Bool :=
  scan (inOrder (entries F m)) C start count

variable {F : FrameData} {C : ℕ → ℕ → ℤ}

theorem join {a b c : ℕ} (h : test F m C a b = true) (k : test F m C (a+b) c = true) :
    test F m C a (b+c) = true := scan_join h k

theorem checked_of_test (hl : 11 ≤ m) (hu : m ≤ 16)
    (hf : F.Good m 40) (hp : PairReady F m) (hs : SymU m)
    (hC : VerifiedGrid (dim m) C) (h : test F m C 0 (dim m) = true) :
    Secant.Joint.Checked m :=
  checked_of_negative (negative_of_scan hC (matrix_symm hs)
    (valid_entries hf hp (sector_ready hl hu)) h)

end Erdos1045.SecantMatrix.Joint
