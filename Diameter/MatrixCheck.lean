module

public import Diameter.MatrixCertificate
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace Erdos1045.SecantMatrix

/-- A sum over consecutive integer indices with a reduction rule at successors. -/
def sumZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => sumZ f n + f n

theorem sumZ_eq (f : ℕ → ℤ) (n : ℕ) : sumZ f n = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range f n]
  induction n with
  | zero => simp [sumZ]
  | succ n ih => rw [sumZ, Finset.sum_range_succ, ih]

def allRows (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allRows f n && f n

theorem allRows_sound {f : ℕ → Bool} {n : ℕ} (h : allRows f n = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => exact fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    rw [allRows, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact ih h.1 i hlt
    · exact h.2

def dotZ (k : ℕ) (Z : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  sumZ (fun t => Z i t * Z j t) k

def rowZ (n k : ℕ) (Z : ℕ → ℕ → ℤ) (B : ℕ → ℕ → Bounds) (i : ℕ) : ℤ :=
  sumZ (fun j => margin (decide (i = j)) (B i j) (dotZ k Z i j)) n

/-- A Boolean test on integer tables, with separate matrix and factor dimensions. -/
def check (n k : ℕ) (Z : ℕ → ℕ → ℤ) (B : ℕ → ℕ → Bounds) : Bool :=
  allRows (fun i => decide (0 < rowZ n k Z B i)) n

theorem check_passes {n k : ℕ} {Z : ℕ → ℕ → ℤ} {B : ℕ → ℕ → Bounds}
    (h : check n k Z B = true) :
    Passes (fun (i : Fin n) (j : Fin k) => Z i.val j.val)
      (fun (i j : Fin n) => B i.val j.val) := by
  intro i
  have hpos : 0 < rowZ n k Z B i.val := of_decide_eq_true (allRows_sound h i.val i.isLt)
  simp only [rowZ, dotZ, sumZ_eq] at hpos
  simp only [rowMargin, gram]
  simpa only [Fin.val_inj] using hpos

theorem negDef_of_check {n k : ℕ} {Z : ℕ → ℕ → ℤ} {B : ℕ → ℕ → Bounds}
    {A : Fin n → Fin n → ℝ} {b : ℤ} (hs : ∀ i j, A i j = A j i)
    (hB : ∀ i j : Fin n, (B i.val j.val).Holds (-((b : ℝ)^2) * A i j))
    (h : check n k Z B = true) : NegDef A :=
  negDef_of_passes hs hB (check_passes h)

/-- The unsigned digit in position `i` in a base-`2^w` row. -/
def digit (w row i : ℕ) : ℕ := (row >>> (i * w)) &&& (2^w - 1)

/-- Signed entries use a bias of half a digit. -/
def signedDigit (w row i : ℕ) : ℤ := (digit w row i : ℤ) - ((2 : ℕ)^(w-1) : ℕ)

/-- Read a packed lower triangular integer factor with zeroes above the diagonal. -/
def triangular (w : ℕ) (rows : ℕ → ℕ) (i j : ℕ) : ℤ :=
  if j ≤ i then signedDigit w (rows i) j else 0

/-- Decode a symmetric interval matrix from lower endpoints and unsigned lengths. -/
def packedBounds (w v : ℕ) (rows widths : ℕ → ℕ) (i j : ℕ) : Bounds :=
  let r := max i j
  let c := min i j
  let l := signedDigit w (rows r) c
  ⟨l, l + (digit v (widths r) c : ℤ)⟩

end Erdos1045.SecantMatrix
