module

public import Diameter.ProjectionCholeskyProof
public import Diameter.MatrixPackedCheck
public import Mathlib.Data.Nat.Bitwise
import Diameter.BuildGroup0027

/-!
# Unsigned Cholesky updates on the unprocessed columns

The packed rows shrink at each step. Centering the column at a fixed
positive integer makes all operations in the update natural arithmetic.
-/

@[expose] public section

namespace Erdos1045.SecantMatrix

namespace Cholesky.Quick

abbrev Table := ℕ → ℕ → ℤ
def U : ℕ := 100000000000000000
def B : ℕ := 340282366920938463463374607431768211456
def H : ℕ := 170141183460469231731687303715884105728
def A (C : Table) (i j : ℕ) : ℕ := (C i j * 100000000000000000 + 170141183460469231731687303715884105728).toNat

def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => pack f m + (f m <<< (128*m))

def ones (m : ℕ) := pack (fun _ => 1) m

def d (C : Table) (k : ℕ) (R : ℕ → ℕ) :=
  Cholesky.newton (A C k k - R k % B - 60000000000000000000) 6

def coeff (C : Table) (k : ℕ) (R : ℕ → ℕ) (i : ℕ) :=
  let p := d C k R
  (A C i k + U*p - R i % B) / p

def advance (V M x r : ℕ) :=
  r / B + x*V + U*M - (x*M + U*V)

def rows (n : ℕ) (C : Table) : ℕ → ℕ → ℕ
  | 0 => fun _ => H * ones n
  | k+1 =>
    let R := rows n C k
    let v := coeff C k R
    let P := pack (fun t => v (k+1+t)) (n-(k+1))
    let M := U * ones (n-(k+1))
    fun i => advance P M (v i) (R i)

def good (n : ℕ) (C : Table) (k : ℕ) :=
  let R := rows n C k
  let p := d C k R
  decide (0 < p) && decide (p ≤ U) &&
  decide (R k % B + p*p + 60000000000000000000 ≤ A C k k) &&
    allRows (fun t =>
      let v := coeff C k R (k+1+t)
      decide (0 < v) && decide (v ≤ 200000000000000000)) (n-(k+1))

def test (n : ℕ) (C : Table) := allRows (good n C) n

end Cholesky.Quick

end Erdos1045.SecantMatrix

