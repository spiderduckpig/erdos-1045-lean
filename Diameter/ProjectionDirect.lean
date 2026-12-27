module

public import Diameter.ProjectionCholeskySlim
public import Diameter.MatrixFixedScan
import Diameter.BuildGroup0056

/-!
# Direct fixed-grid negative definiteness

The nearest center comes from the computed coefficient. The radius test
is independent of its rounding direction and uses half a grid unit.
No separate table of centers or triangular factors is required.
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed.Automatic

abbrev Table := ℕ → ℕ → Ball

def atNat (f : ℕ → Ball) : ℕ → Ball
  | 0 => f 0
  | k+1 => f (k+1)

def get (T : Table) (i j : ℕ) := atNat (fun a => atNat (T a) j) i

theorem atNat_eq (f : ℕ → Ball) : atNat f = f := by
  funext i
  cases i <;> rfl

theorem get_eq (T : Table) (i j : ℕ) : get T i j = T i j := by
  simp only [get,atNat_eq]

def center (T : Table) (i j : ℕ) : ℤ :=
  ((cube:ℤ)/2 - 1000000000 * (get T i j).c) / (cube:ℤ)

def tight (T : Table) (i j : ℕ) : Bool :=
  decide (2000000000 * (get T i j).r ≤ (cube:ℤ))

def test (n : ℕ) (T : Table) : Bool :=
  allRows (fun i => allRows (tight T i) (i+1)) n &&
    Cholesky.Slim.test n (center T)

variable {n i j : ℕ} {T : Table}

theorem fits (h : tight T i j = true) : Fits cube (T i j) (center T i j) := by
  have hr := of_decide_eq_true h
  let v := (cube:ℤ)/2 - 1000000000 * (get T i j).c
  have hc : (0:ℤ) < (cube:ℤ) := by decide
  have he : 2 * ((cube:ℤ)/2) = (cube:ℤ) := by decide
  have hu := Int.emod_lt_of_pos v hc
  have hl := Int.emod_nonneg v hc.ne'
  rw [Int.emod_def] at hu hl
  rw [← get_eq T i j, Fits, center]
  rw [← le_sub_iff_add_le, abs_le]
  unfold v at hu hl
  constructor <;> linarith only [he,hu,hl,hr]

theorem verified (hn : n ≤ 256) (h : test n T = true) :
    VerifiedGrid n (center T) ∧ scan T (center T) 0 n = true := by
  rw [test, Bool.and_eq_true] at h
  refine ⟨Cholesky.Slim.verified hn h.2,scan_iff.mpr ?_⟩
  intro i _ hi j hj
  exact fits (allRows_sound (allRows_sound h.1 i (by omega)) j (by omega))

theorem negative {ι : Type*} [Fintype ι] {F : FTable ι} {A : Mat ι} (e : ι ≃ Fin n)
    (hn : n ≤ 256) (ha : Sym A) (hv : Valid F A)
    (he : ∀ i j, T (e i).val (e j).val = F i j) (h : test n T = true) : NegDef A :=
  let hc := verified hn h
  VerifiedGrid.negative (e := e) hc.1 ha (onGrid_of_scan hv he hc.2)

theorem stationary {m : ℕ} {F : FTable (Coord m)} {A : Mat (Coord m)} (hn : 2*m ≤ 256)
    (ha : Sym A) (hv : Valid F A) (h : test (2*m) (plain F) = true) : NegDef A :=
  let hc := verified hn h
  VerifiedGrid.negative (e := order m) hc.1 ha (hv.plain_onGrid hc.2)

theorem exclusion {m : ℕ} {F : FTable (Option (Coord m))} {A : Mat (Option (Coord m))}
    (hn : 2*m+1 ≤ 256) (ha : Sym A) (hv : Valid F A)
    (h : test (2*m+1) (extended F) = true) : NegDef A :=
  let hc := verified hn h
  VerifiedGrid.negative (e := affineOrder m) hc.1 ha (hv.extended_onGrid hc.2)

end Erdos1045.SecantMatrix.Fixed.Automatic
