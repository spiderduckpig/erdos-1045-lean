module

public import Diameter.MatrixPacked
public import Diameter.MatrixIndex
public import Diameter.MatrixGrid
import Diameter.BuildAfterMatrixDigits

/-!
# Columnwise reconstruction of an integer Cholesky factor

Each accumulated row represents the Gram matrix of the columns already
computed. Recovering the next column uses only its lower triangle. A
single packed update then accounts for the whole outer product.
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Cholesky

open Packed

def base : ℤ := 340282366920938463463374607431768211456
def bias : ℤ := 170141183460469231731687303715884105728
def unit : ℤ := 100000000000000000
def reserve : ℤ := 60000000000000000000

def newton (a : ℕ) : ℕ → ℕ
  | 0 => 2 ^ (a.log2 / 2 + 1)
  | t+1 => let x := newton a t; (x + a / x) / 2

def pivot (r : ℤ) : ℤ := (newton (r - reserve).toNat 6 : ℕ)

def zeroGram (n : ℕ) : ℤ := encode base n (fun _ => bias)

def residualAt (C : Table) (k : ℕ) (R : ℕ → ℤ) (i : ℕ) : ℤ :=
  C i k * unit - (read base (R i) k - bias)

def column (C : Table) (k : ℕ) (R : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i < k then 0 else
    let d := pivot (residualAt C k R k)
    if i = k then d else residualAt C k R i / d

def rows (n : ℕ) (C : Table) : ℕ → ℕ → ℤ
  | 0 => fun _ => zeroGram n
  | k+1 =>
    let R := rows n C k
    let z := column C k R
    fun i => R i + z i * encode base n z

def factor (n : ℕ) (C : Table) (i k : ℕ) : ℤ :=
  column C k (rows n C k) i

def good (n : ℕ) (C : Table) (k : ℕ) : Bool :=
  let R := rows n C k
  let r := residualAt C k R k
  let d := pivot r
  decide (0 < d) && decide (reserve ≤ r - d*d) &&
    allRows (fun i => decide ((column C k R i).natAbs ≤ 100000000000000000)) n

def test (n : ℕ) (C : Table) : Bool := allRows (good n C) n

end Erdos1045.SecantMatrix.Cholesky
