module

public import Diameter.MatrixCheck
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.DivMod
import Diameter.BuildAfterStationaryDerivative

@[expose] public section

namespace Erdos1045.SecantMatrix.Packed

abbrev Table := ℕ → ℕ → ℤ

/-- Encode a row as an integer polynomial evaluated at the radix. -/
def encode (b : ℤ) (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  sumZ (fun j => f j * b ^ j) n

theorem encode_eq (b : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    encode b n f = ∑ j ∈ Finset.range n, f j * b ^ j := by
  rw [encode, sumZ_eq, Fin.sum_univ_eq_sum_range (fun j => f j * b ^ j)]

theorem encode_succ (b : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    encode b (n+1) f = f 0 + b * encode b n (fun j => f (j+1)) := by
  rw [encode_eq, Finset.sum_range_succ', encode_eq, pow_zero, mul_one, add_comm, Finset.mul_sum]
  exact congrArg (f 0 + ·) (Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring)

theorem encode_add (b : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    encode b n (fun i => f i + g i) = encode b n f + encode b n g := by
  simp only [encode_eq, add_mul, Finset.sum_add_distrib]

theorem encode_sub (b : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    encode b n (fun i => f i - g i) = encode b n f - encode b n g := by
  simp only [encode_eq, sub_mul, Finset.sum_sub_distrib]

theorem encode_mul (b : ℤ) (n : ℕ) (a : ℤ) (f : ℕ → ℤ) :
    encode b n (fun i => a * f i) = a * encode b n f := by
  simp only [encode_eq, mul_assoc, Finset.mul_sum]

/-- Signed rows need no sign digits if the absolute difference of corresponding
coefficients is strictly less than the base. -/
theorem eq_of_encode_eq {b : ℤ} {n : ℕ} {f g : ℕ → ℤ} (hb : 0 < b)
    (h : encode b n f = encode b n g) (hs : ∀ j < n, |f j - g j| < b) :
    ∀ j < n, f j = g j := by
  induction n generalizing f g with
  | zero => exact fun _ hj => False.elim (Nat.not_lt_zero _ hj)
  | succ n ih =>
    rw [encode_succ, encode_succ] at h
    have hd : b ∣ f 0 - g 0 :=
      ⟨encode b n (fun j => g (j+1)) - encode b n (fun j => f (j+1)), by
        rw [mul_sub]
        linarith only [h]⟩
    have ⟨hlo, hhi⟩ := abs_lt.mp (hs 0 (Nat.succ_pos n))
    have he : f 0 = g 0 := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))
    rw [he, add_right_inj, mul_right_inj' hb.ne'] at h
    intro j hj
    cases j with
    | zero => exact he
    | succ j => exact ih h (fun k hk => hs _ (Nat.succ_lt_succ hk)) j (Nat.lt_of_succ_lt_succ hj)

/-- The ordinary digit of a nonnegative packed row. -/
def read (b z : ℤ) (j : ℕ) : ℤ := z / b^j % b

theorem read_encode {b : ℤ} {n : ℕ} {f : ℕ → ℤ} (hb : 0 < b)
    (hf : ∀ j < n, 0 ≤ f j ∧ f j < b) (j : ℕ) (hj : j < n) :
    read b (encode b n f) j = f j := by
  induction n generalizing f j with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ n ih =>
    obtain ⟨h0, h1⟩ := hf 0 (Nat.succ_pos n)
    rw [encode_succ]
    cases j with
    | zero =>
      rw [read, pow_zero, Int.ediv_one, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
    | succ j =>
      rw [read, pow_succ', ← Int.ediv_ediv_of_nonneg hb.le, Int.add_mul_ediv_left _ _ hb.ne',
        Int.ediv_eq_zero_of_lt h0 h1, zero_add]
      exact ih (f := fun k => f (k+1)) (fun k hk => hf _ (Nat.succ_lt_succ hk)) j
        (Nat.lt_of_succ_lt_succ hj)

/-- One entry of the ordinary integer matrix product. -/
def entry (k : ℕ) (A B : Table) (i j : ℕ) : ℤ :=
  sumZ (fun t => A i t * B t j) k

/-- All columns of a product row at once. -/
def productRow (k : ℕ) (A : Table) (Y : ℕ → ℤ) (i : ℕ) : ℤ :=
  sumZ (fun t => A i t * Y t) k

theorem productRow_eq (b : ℤ) (n k : ℕ) (A B : Table) (i : ℕ) :
    productRow k A (fun t => encode b n (B t)) i = encode b n (entry k A B i) := by
  simp only [productRow, encode_eq, entry, sumZ_eq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm

theorem entry_bound {n k : ℕ} {A B : Table} {a d : ℤ} {i j : ℕ}
    (ha : ∀ t < k, |A i t| ≤ a) (hd : ∀ t < k, ∀ j < n, |B t j| ≤ d) (hj : j < n) :
    |entry k A B i j| ≤ (k : ℤ) * (a * d) := by
  rw [entry, sumZ_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ht : ∀ t : Fin k, |A i t.val * B t.val j| ≤ a * d := by
    intro t
    rw [abs_mul]
    exact mul_le_mul (ha t.val t.isLt) (hd _ t.isLt j hj) (abs_nonneg _)
      ((abs_nonneg _).trans (ha _ t.isLt))
  exact (Finset.sum_le_sum (fun t _ => ht t)).trans_eq (by simp)

def fetch (b bias : ℤ) (n k : ℕ) (A : Table) (Y : ℕ → ℤ) (i j : ℕ) : ℤ :=
  read b (productRow k A Y i + encode b n (fun _ => bias)) j - bias

/-- Exact product recovery from packed rows. Biasing is applied after the dot
product. In particular both input matrices may have negative entries. -/
theorem fetch_eq {b bias a d : ℤ} {n k i j : ℕ} {A B : Table} {Y : ℕ → ℤ}
    (hb : 0 < b) (hl : (k : ℤ) * (a * d) ≤ bias) (hu : (k : ℤ) * (a * d) + bias < b)
    (ha : ∀ t < k, |A i t| ≤ a) (hd : ∀ t < k, ∀ j < n, |B t j| ≤ d)
    (hy : ∀ t < k, Y t = encode b n (B t)) (hj : j < n) :
    fetch b bias n k A Y i j = entry k A B i j := by
  have he : productRow k A Y i = productRow k A (fun t => encode b n (B t)) i := by
    simp only [productRow, sumZ_eq]
    exact Finset.sum_congr rfl fun t _ => congrArg (A i t.val * ·) (hy _ t.isLt)
  have hv : ∀ q < n, 0 ≤ entry k A B i q + bias ∧ entry k A B i q + bias < b := by
    intro q hq
    obtain ⟨hl', hu'⟩ := abs_le.mp (entry_bound ha hd hq)
    exact ⟨by linarith only [hl, hl'], by linarith only [hu, hu']⟩
  rw [fetch, he, productRow_eq, ← encode_add, read_encode hb hv j hj, add_sub_cancel_right]

end Erdos1045.SecantMatrix.Packed
