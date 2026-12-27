module

public import Diameter.MatrixFixedSector
public import Diameter.MatrixSymm
public import Diameter.MatrixPackedCheck

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed

variable {n m : ℕ} {ι : Type*}

/-- Decode a row in the interleaved coordinate order. The extra row at
index `2*n` is the constant coordinate. -/
def coordinate (n i : ℕ) : Option (Coord n) :=
  if h : i / 2 < n then some (⟨i / 2, h⟩, decide (i % 2 = 1)) else none

theorem coordinate_order (p : Coord n) :
    coordinate n (order n p).val = some p := by
  rcases p with ⟨i,b⟩
  cases b
  · rw [order_re, coordinate, dite_eq_left (by omega)]
    congr 2
    · exact Fin.ext (by simp)
    · exact decide_eq_false (by omega)
  · rw [order_im, coordinate, dite_eq_left (by omega)]
    congr 2
    · exact Fin.ext (by simp; omega)
    · exact decide_eq_true (by omega)

theorem coordinate_affineOrder (p : Option (Coord n)) :
    coordinate n (affineOrder n p).val = p := by
  cases p with
  | none => rw [affineOrder_none, Fin.val_last, coordinate, dite_eq_right (by omega)]
  | some p => rw [affineOrder_some, Fin.val_castSucc, coordinate_order]

def plain (F : FTable (Coord n)) (i j : ℕ) : Ball :=
  match coordinate n i, coordinate n j with
  | some p, some q => F p q
  | _, _ => 0

def extended (F : FTable (Option (Coord n))) (i j : ℕ) : Ball :=
  F (coordinate n i) (coordinate n j)

/-- A batch of consecutive lower-triangular rows. -/
def scan (F : ℕ → ℕ → Ball) (C : ℕ → ℕ → ℤ) (start count : ℕ) : Bool :=
  allRows (fun t => allRows (fun j =>
    decide (Fits cube (F (start+t) j) (C (start+t) j))) (start+t+1)) count

variable {F : ℕ → ℕ → Ball} {C : ℕ → ℕ → ℤ} {a b c : ℕ}

theorem scan_iff : scan F C a b = true ↔
    ∀ i, a ≤ i → i < a+b → ∀ j, j ≤ i → Fits cube (F i j) (C i j) := by
  simp only [scan, Packed.allRows_iff, decide_eq_true_eq, Nat.lt_succ_iff]
  constructor
  · intro h i hai hib j hji
    have h' := h (i-a) (by omega)
    rw [Nat.add_sub_of_le hai] at h'
    exact h' j hji
  · intro h t ht
    exact h _ (by omega) (by omega)

theorem scan_join (h₁ : scan F C a b = true) (h₂ : scan F C (a+b) c = true) :
    scan F C a (b+c) = true := by
  rw [scan_iff] at h₁ h₂ ⊢
  intro i hi hi'
  rcases lt_or_ge i (a+b) with h | h
  · exact h₁ i hi h
  · exact h₂ i h (by omega)

theorem onGrid_of_scan {A : Mat ι} {M : FTable ι} {d : ℕ}
    {e : ι ≃ Fin d} (hv : Valid M A)
    (hF : ∀ i j, F (e i).val (e j).val = M i j) (h : scan F C 0 d = true) :
    OnGrid e C A := by
  intro i j hji
  have hf := scan_iff.mp h (e i).val (Nat.zero_le _) (by simp)
    (e j).val hji
  rw [hF] at hf
  exact hf.bound (by decide) (degreeThree_eq ▸ hv i j)

theorem Valid.plain_onGrid {A : Mat (Coord n)} {M : FTable (Coord n)}
    (hv : Valid M A) (h : scan (plain M) C 0 (2*n) = true) : OnGrid (order n) C A := by
  refine onGrid_of_scan hv ?_ h
  intro i j
  simp only [plain, coordinate_order]

theorem Valid.extended_onGrid {A : Mat (Option (Coord n))} {M : FTable (Option (Coord n))}
    (hv : Valid M A) (h : scan (extended M) C 0 (2*n+1) = true) :
    OnGrid (affineOrder n) C A := by
  refine onGrid_of_scan hv ?_ h
  intro i j
  simp only [extended, coordinate_affineOrder]

open Enclosure

variable [Fintype ι] [NeZero m] {B : PairData n ι} {D : SectorData m}
    {S : SectorBoxes m} {V : RowBoxes m (Coord n)} {U : Rows m (Coord n)}
    {z : Fin n → ℂ} {L K : Fin n → Fin n → ℝ} {lam : ι → ℝ}

theorem stationary_negative (hC : VerifiedGrid (2*n) C) (e : ι → Fin n × Fin n)
    (hB : B.Holds z L K lam) (hS : S.Holds D) (hV : V.Holds U)
    (h : scan (plain (rawStationary B e S V)) C 0 (2*n) = true) :
    NegDef (stationaryMatrix z L K e lam D U) := by
  apply hC.negative (e := order n) (A := stationaryMatrix z L K e lam D U) (symmetrize_symm _)
  rw [Sym.stationary_eq]
  exact (valid_stationary e hB hS hV).plain_onGrid h

end Erdos1045.SecantMatrix.Fixed
