module

public import Diameter.MatrixPacked
import Diameter.BuildGroup0007

@[expose] public section

namespace Erdos1045.SecantMatrix.Packed

theorem allRows_iff {f : ℕ → Bool} {n : ℕ} :
    allRows f n = true ↔ ∀ i < n, f i = true := by
  refine ⟨allRows_sound, ?_⟩
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro h
    rw [allRows, Bool.and_eq_true]
    exact ⟨ih fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

def bounded (a : ℤ) (m n : ℕ) (A : Table) : Bool :=
  allRows (fun i => allRows (fun j => decide (|A i j| ≤ a)) n) m

theorem bounded_iff {a : ℤ} {m n : ℕ} {A : Table} :
    bounded a m n A = true ↔ ∀ i < m, ∀ j < n, |A i j| ≤ a := by
  simp only [bounded, allRows_iff, decide_eq_true_eq]

/-- A safe radix and bias, and independent magnitude bounds for two integer tables. -/
structure Radix where
  base : ℤ
  bias : ℤ
  left : ℤ
  right : ℤ

def Radix.safe (r : Radix) (m n k : ℕ) (A B : Table) : Bool :=
  decide (0 < r.base ∧ (k : ℤ) * (r.left * r.right) ≤ r.bias ∧
    (k : ℤ) * (r.left * r.right) + r.bias < r.base) &&
    bounded r.left m k A && bounded r.right k n B

def Radix.mul (r : Radix) (n k : ℕ) (A B : Table) : Table :=
  fetch r.base r.bias n k A (fun t => encode r.base n (B t))

theorem Radix.mul_eq {r : Radix} {m n k : ℕ} {A B : Table}
    (h : r.safe m n k A B = true) {i j : ℕ} (hi : i < m) (hj : j < n) :
    r.mul n k A B i j = entry k A B i j := by
  simp only [Radix.safe, Bool.and_eq_true, decide_eq_true_eq, bounded_iff] at h
  obtain ⟨⟨⟨hb, hl, hu⟩, ha⟩, hd⟩ := h
  exact fetch_eq hb hl hu (ha i hi) hd (fun _ _ => rfl) hj

/-- A test of all product entries against a supplied target. -/
def close (r : Radix) (m n k : ℕ) (A B target : Table) (tol : ℤ) : Bool :=
  r.safe m n k A B &&
    allRows (fun i => allRows (fun j =>
      decide (|target i j - r.mul n k A B i j| ≤ tol)) n) m

theorem close_sound {r : Radix} {m n k : ℕ} {A B target : Table} {tol : ℤ}
    (h : close r m n k A B target tol = true) :
    ∀ i < m, ∀ j < n, |target i j - entry k A B i j| ≤ tol := by
  rw [close, Bool.and_eq_true] at h
  intro i hi j hj
  rw [← Radix.mul_eq h.1 hi hj]
  exact of_decide_eq_true (allRows_sound (allRows_sound h.2 i hi) j hj)

/-- The packed test can replace the direct cubic test without changing its API. -/
theorem close_implies_direct {r : Radix} {m n k : ℕ} {A B target : Table} {tol : ℤ}
    (h : close r m n k A B target tol = true) :
    allRows (fun i => allRows (fun j =>
      decide (|target i j - entry k A B i j| ≤ tol)) n) m = true := by
  simp only [allRows_iff, decide_eq_true_eq]
  exact close_sound h

/-- Matrix margins using the product of an integer factor and its transpose. -/
def gramCheck (r : Radix) (n k : ℕ) (Z : Table) (B : ℕ → ℕ → Bounds) : Bool :=
  let T := fun t j => Z j t
  r.safe n n k Z T &&
    allRows (fun i => decide (0 < sumZ (fun j =>
      margin (decide (i = j)) (B i j) (r.mul n k Z T i j)) n)) n

theorem gramCheck_sound {r : Radix} {n k : ℕ} {Z : Table} {B : ℕ → ℕ → Bounds}
    (h : gramCheck r n k Z B = true) : check n k Z B = true := by
  simp only [gramCheck, Bool.and_eq_true, allRows_iff, decide_eq_true_eq] at h
  rw [check, allRows_iff]
  intro i hi
  apply decide_eq_true
  have he : rowZ n k Z B i = sumZ (fun j =>
      margin (decide (i = j)) (B i j) (r.mul n k Z (fun t j => Z j t) i j)) n := by
    simp only [rowZ, sumZ_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Radix.mul_eq h.1 hi j.isLt]
    rfl
  exact he.symm ▸ h.2 i hi

end Erdos1045.SecantMatrix.Packed
