module

public import Diameter.StationaryPacked
import Diameter.BuildAfterWordLowData

/-! # A fixed-point proposal for a stationary preconditioner -/

@[expose] public section

namespace Erdos1045.Stationary.Proposal.Elimination

open Grid

abbrev Rows := Array ℤ

def scale : ℤ := 2^160

def ones (d : ℕ) : ℤ := ((2:ℤ)^(384*(2*d))-1)/(2^384-1)

def bias (d : ℕ) : ℤ := ones d * 2^383

def initial (d : ℕ) (b : Table) : Rows :=
  ((List.range d).map fun i =>
    bias d + SecantMatrix.Packed.encode (2^384) d (fun j => b i j * scale / 10^19) +
      scale * 2^(384*(d+i))).toArray

def entry (row : ℤ) (j : ℕ) : ℤ := SecantMatrix.signedDigit 384 row.toNat j

/-- Apply the same factor to every entry, removing the lower 160 bits
in each cell by a single shift and mask. -/
def scaled (d : ℕ) (row t : ℤ) : ℤ :=
  let q := (bias d + t * (row - bias d)).toNat
  let a := (q >>> 160) &&& (ones d * (2^224 - 1)).toNat
  (a : ℤ) - ones d * 2^223

def pivot (a : Rows) (k : ℕ) : ℕ :=
  (List.range a.size).foldl (fun best i =>
    if k ≤ i ∧ |entry (a[i]?.getD 0) k| > |entry (a[best]?.getD 0) k|
    then i else best) k

def step (a : Rows) (k : ℕ) : Rows :=
  let j := pivot a k
  let r := a[j]?.getD 0
  let u := bias a.size + scaled a.size r (scale^2 / entry r k)
  ((List.range a.size).map fun i =>
    if i = k then u else
      let v := a[if i = j then k else i]?.getD 0
      let t := entry v k
      if t = 0 then v else v - scaled a.size u t).toArray

/-- Pivoting, truncation and clipping serve only to propose entries. The
resulting table must pass the independent norm and defect tests. -/
def preconditioner (d : ℕ) (b : Table) : Table :=
  let a := (List.range d).foldl step (initial d b)
  fun i j => max (-(2^71)) (min (2^71) (entry (a[i]?.getD 0) (d+j) * 10^14 / scale))

theorem bounded (d : ℕ) (b : Table) (i j : ℕ) :
    |preconditioner d b i j| ≤ 2^71 := by
  unfold preconditioner
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

end Erdos1045.Stationary.Proposal.Elimination
