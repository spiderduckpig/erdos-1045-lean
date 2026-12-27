module

public import Diameter.FiltersBoundary

@[expose] public section

namespace Erdos1045.Filters.Packed

/-- Transpose the list of masks once. Every representative has the
same mask columns, up to complementation. -/
def maskColumn (m i : ℕ) : ℕ := column (masks m) (fun t => t.testBit i)

def transpose (m : ℕ) : List ℕ := (List.range m).map (maskColumn m)

def pick (m i : ℕ) : ℕ := (transpose m).getD i (maskColumn m i)

theorem pick_eq (m i : ℕ) : pick m i = maskColumn m i := by
  by_cases h : i < m
  · simp [pick, transpose, List.getD, h]
  · simp [pick, transpose, List.getD, h]

theorem column_map (xs : List ℕ) (g : ℕ → ℕ) (f : ℕ → Bool) :
    column (xs.map g) f = column xs (fun t => f (g t)) := by
  unfold column
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, encode, ih]

def ones (m : ℕ) := column (masks m) (fun _ => true)

def rowBit (m r i : ℕ) : ℕ :=
  (if r.testBit i then ones m else 0) ^^^ pick m i

theorem rowBit_eq (m r i : ℕ) :
    rowBit m r i = column (neighbors m r) (fun x => x.testBit i) := by
  have he : (if r.testBit i then ones m else 0) = column (masks m) (fun _ => r.testBit i) := by
    cases r.testBit i with
    | true => rfl
    | false => exact (encode_zero _).symm
  rw [rowBit, he, pick_eq, maskColumn, column_xor, neighbors, column_map]
  simp only [Nat.testBit_xor]

def fastCharge (m r : ℕ) (f : Fee) : ℕ :=
  let d := rowBit m r f.i ^^^ rowBit m r f.j
  let c := if f.price.diff then d else ones m ^^^ d
  c * f.price.amount

theorem fastCharge_eq (m r : ℕ) (f : Fee) :
    fastCharge m r f = charge (neighbors m r) f := by
  have he : ones m = column (neighbors m r) (fun _ => true) := by
    rw [neighbors, column_map]
    rfl
  simp only [fastCharge, charge, he, rowBit_eq]

def fastClose (m : ℕ) (rs : List ℕ) (limit : ℕ) (fs : List Fee) (r : ℕ) : Bool :=
  let z := fs.foldr (fun f a => fastCharge m r f + a) 0
  scan m rs limit (neighbors m r) z

theorem fastClose_eq (m : ℕ) (rs : List ℕ) (limit : ℕ) (fs : List Fee) :
    fastClose m rs limit fs = closeCheck m rs limit fs := by
  funext r
  simp only [fastClose, closeCheck, charges, fastCharge_eq]

def fastCheck (m : ℕ) (rs : List ℕ) (p : List Price) (limit : ℕ) : Bool :=
  orbitCheck m rs (balancedCode m) &&
  decide (sumFees (fees m p) < base) &&
  rs.all (fastClose m rs limit (fees m p))

theorem fastCheck_eq (m : ℕ) (rs : List ℕ) (p : List Price) (limit : ℕ) :
    fastCheck m rs p limit = reverseCheck m rs p limit := by
  rw [fastCheck, fastClose_eq]
  rfl

end Erdos1045.Filters.Packed
