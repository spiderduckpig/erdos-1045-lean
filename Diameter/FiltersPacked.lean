module

public import Diameter.FiltersCost
import Diameter.BuildAfterSecantTicks126

@[expose] public section

namespace Erdos1045.Filters.Packed

/-- Fixed width for independent nonnegative counters. -/
def base : ℕ := 2 ^ 32

def encode (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => f x + base * encode f xs

theorem encode_add (f g : ℕ → ℕ) (xs : List ℕ) :
    encode (fun x => f x + g x) xs = encode f xs + encode g xs := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    rw [encode, ih, encode, encode]
    ring

theorem encode_mul (f : ℕ → ℕ) (a : ℕ) (xs : List ℕ) :
    encode (fun x => f x * a) xs = encode f xs * a := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    rw [encode, ih, encode]
    ring

theorem encode_zero (xs : List ℕ) : encode (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encode, ih]

theorem low (a : Bool) (x : ℕ) {i : ℕ} (hi : i < 32) :
    (a.toNat + base * x).testBit i = a.toNat.testBit i := by
  have h := Nat.testBit_mod_two_pow (a.toNat + base * x) 32 i
  have ha : a.toNat < 2 ^ 32 := by cases a <;> decide
  rw [show (a.toNat + base * x) % 2 ^ 32 = a.toNat by
        rw [base, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha],
      decide_eq_true hi, Bool.true_and] at h
  exact h.symm

theorem high (a : Bool) (x i : ℕ) :
    (a.toNat + base * x).testBit (32 + i) = x.testBit i := by
  have ha : a.toNat < 2 ^ 32 := by cases a <;> decide
  rw [← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow, base,
    Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, zero_add]

theorem join_xor (a b : Bool) (x y : ℕ) :
    ((a.toNat + base * x) ^^^ (b.toNat + base * y)) =
    (a ^^ b).toNat + base * (x ^^^ y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases h : i < 32
  · rw [low a x h, low b y h, low _ _ h, ← Nat.testBit_xor]
    cases a <;> cases b <;> rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [high, high, high, Nat.testBit_xor]

def column (xs : List ℕ) (f : ℕ → Bool) := encode (fun x => (f x).toNat) xs

theorem column_xor (xs : List ℕ) (f g : ℕ → Bool) :
    (column xs f ^^^ column xs g) = column xs (fun x => f x ^^ g x) := by
  induction xs with
  | nil => simp [column, encode]
  | cons x xs ih =>
    change ((f x).toNat + base * column xs f) ^^^
      ((g x).toNat + base * column xs g) =
      (f x ^^ g x).toNat + base * column xs (fun x => f x ^^ g x)
    rw [join_xor, ih]

/-- All words in xs are evaluated simultaneously. -/
def charge (xs : List ℕ) (f : Fee) : ℕ :=
  let d := column xs (fun x => x.testBit f.i) ^^^ column xs (fun x => x.testBit f.j)
  let c := if f.price.diff then d else column xs (fun _ => true) ^^^ d
  c * f.price.amount

theorem charge_eq (xs : List ℕ) (f : Fee) :
    charge xs f = encode f.cost xs := by
  have eq : encode f.cost xs = column xs f.applies * f.price.amount :=
    encode_mul (fun x => (f.applies x).toNat) f.price.amount xs
  unfold charge
  rw [column_xor, eq]
  dsimp only
  apply congrArg (· * f.price.amount)
  split
  next h =>
    apply congrArg (column xs)
    funext x
    simp [Fee.applies, h]
  next h =>
    rw [column_xor]
    apply congrArg (column xs)
    funext x
    simp [Fee.applies, h]

def charges (xs : List ℕ) (fs : List Fee) : ℕ :=
  fs.foldr (fun f z => charge xs f + z) 0

theorem charges_eq (xs : List ℕ) (fs : List Fee) :
    charges xs fs = encode (cost fs) xs := by
  induction fs with
  | nil =>
    rw [show cost [] = fun _ => 0 by funext x; simp [cost], encode_zero]
    rfl
  | cons f fs ih =>
    have h : cost (f :: fs) = fun x => f.cost x + cost fs x := by
      funext x
      simp [cost]
    change charge xs f + charges xs fs = _
    rw [h, encode_add, charge_eq, ih]

def sumFees (fs : List Fee) := (fs.map fun f => f.price.amount).sum

theorem cost_le (fs : List Fee) (x : ℕ) : cost fs x ≤ sumFees fs := by
  induction fs with
  | nil => exact le_rfl
  | cons f fs ih =>
    have he : f.cost x ≤ f.price.amount := by
      unfold Fee.cost
      cases f.applies x <;> simp
    simp only [cost, sumFees, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add he ih

theorem extract {fs : List Fee} (h : sumFees fs < base) (x : ℕ) (xs : List ℕ) :
    encode (cost fs) (x :: xs) % base = cost fs x ∧
    encode (cost fs) (x :: xs) / base = encode (cost fs) xs := by
  have hx := (cost_le fs x).trans_lt h
  rw [encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (show 0 < base by decide), Nat.div_eq_of_lt hx, zero_add]
  exact ⟨rfl, rfl⟩

end Erdos1045.Filters.Packed
