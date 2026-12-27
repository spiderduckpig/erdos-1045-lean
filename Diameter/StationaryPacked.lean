module

public import Diameter.StationaryGrid
public import Diameter.MatrixPackedCheck
public import Mathlib.Data.Nat.Bitwise
import Diameter.BuildAfterProjectionRadixRows

/-! # Simultaneous bounds on all signed digits of a product row -/

@[expose] public section

namespace Erdos1045.Stationary.Grid.Packed

open SecantMatrix SecantMatrix.Packed

theorem signed_bound (w row j : ℕ) :
    |signedDigit (w+1) row j| ≤ (2:ℤ)^w := by
  have hu : digit (w+1) row j ≤ (2:ℕ)^(w+1) - 1 := Nat.and_le_right
  rw [pow_succ] at hu
  have ht : (digit (w+1) row j : ℤ) ≤ (2:ℤ)^w * 2 := by
    exact_mod_cast hu.trans (Nat.sub_le _ _)
  rw [signedDigit, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat, abs_le]
  exact ⟨by linarith only [Int.natCast_nonneg (digit (w+1) row j)], by linarith only [ht]⟩

def triangle (w : ℕ) (rows : ℕ → ℕ) (i j : ℕ) : ℤ :=
  signedDigit (w+1) (rows (max i j)) (min i j)

theorem triangle_bound {w : ℕ} (rows : ℕ → ℕ) {v : ℕ} (h : w ≤ v) (i j : ℕ) :
    |triangle w rows i j| ≤ (2:ℤ)^v :=
  (signed_bound _ _ _).trans (pow_le_pow_right₀ (by norm_num) h)

theorem norm_checked {w d : ℕ} (rows : ℕ → ℕ) (hw : w ≤ 71) (hd : d ≤ 381) :
    checkNorm (triangle w rows) d = true := by
  rw [checkNorm, allRows_iff]
  intro i _
  apply decide_eq_true
  rw [sumZ_eq]
  refine (Finset.sum_le_sum fun j _ => triangle_bound rows hw i j.val).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd' : (d:ℤ) ≤ 381 := by exact_mod_cast hd
  exact (mul_le_mul_of_nonneg_right hd' (by norm_num : (0:ℤ) ≤ 2^71)).trans (by norm_num)

def radix : ℤ := 2^192
def bias : ℤ := 2^191
def tol : ℤ := 2^92

/-- With a power-of-two radix a comparison with half the radix is a single bit test. -/
theorem highBit {z : ℤ} (hz : 0 ≤ z) (j : ℕ) :
    z.toNat.testBit (192*j+191) = true ↔ bias ≤ read radix z j := by
  lift z to ℕ using hz
  have he : read radix (z:ℤ) j = ((z / 2^(192*j) % 2^192 : ℕ) : ℤ) := by
    unfold SecantMatrix.Packed.read radix
    rw [Int.natCast_emod, Int.natCast_ediv]
    simp only [Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  rw [he, Int.toNat_natCast, Nat.testBit, Nat.one_and_eq_mod_two,
    Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul, bias]
  generalize z / 2^(192*j) = q
  norm_num
  omega

theorem encode_nonneg {f : ℕ → ℤ} {d : ℕ} (h : ∀ j < d, 0 ≤ f j) :
    0 ≤ encode radix d f := by
  rw [encode_eq]
  exact Finset.sum_nonneg fun j hj =>
    mul_nonneg (h j (Finset.mem_range.mp hj)) (by norm_num [radix])

def mask (d : ℕ) : ℕ := (encode radix d (fun _ => bias)).toNat

theorem mask_true {j d : ℕ} (hj : j < d) : (mask d).testBit (192*j+191) = true := by
  have hm (q : ℕ) (_ : q < d) : 0 ≤ bias ∧ bias < radix := by norm_num [bias, radix]
  rw [mask, highBit (encode_nonneg (fun i hi => (hm i hi).1)),
    read_encode (by norm_num [radix]) hm j hj]

def residual (d : ℕ) (A B : Grid.Table) (i : ℕ) : ℤ :=
  productRow d A (fun t => encode radix d (B t)) i - 10^33 * radix^i

def test (d : ℕ) (z : ℤ) : Bool :=
  let l := z + encode radix d (fun _ => bias + tol)
  let u := z + encode radix d (fun _ => bias - tol)
  decide (l.toNat &&& mask d = mask d ∧ u.toNat &&& mask d = 0)

theorem test_sound {d : ℕ} {f : ℕ → ℤ} (hf : ∀ j < d, |f j| ≤ 2^180)
    (h : test d (encode radix d f) = true) {j : ℕ} (hj : j < d) : |f j| ≤ 10^28 := by
  have hlo (k : ℕ) (hk : k < d) :
      0 ≤ f k + (bias + tol) ∧ f k + (bias + tol) < radix := by
    have hu := abs_le.mp (hf k hk)
    norm_num [bias, tol, radix] at hu ⊢
    omega
  have hhi (k : ℕ) (hk : k < d) :
      0 ≤ f k + (bias - tol) ∧ f k + (bias - tol) < radix := by
    have hu := abs_le.mp (hf k hk)
    norm_num [bias, tol, radix] at hu ⊢
    omega
  simp only [test, decide_eq_true_eq, ← encode_add] at h
  have hl := congrArg (fun x : ℕ => x.testBit (192*j+191)) h.1
  have hu := congrArg (fun x : ℕ => x.testBit (192*j+191)) h.2
  simp only [Nat.testBit_and, mask_true hj, Bool.and_true, Nat.zero_testBit] at hl hu
  rw [highBit (encode_nonneg (fun k hk => (hlo k hk).1)),
      read_encode (by norm_num [radix]) hlo j hj] at hl
  have hu' : ¬bias ≤ f j + (bias - tol) := by
    rw [← read_encode (f := fun k => f k + (bias - tol)) (by norm_num [radix]) hhi j hj,
      ← highBit (encode_nonneg (fun k hk => (hhi k hk).1)), hu]
    decide
  rw [abs_le]
  norm_num [tol] at hl hu' ⊢
  omega

theorem residual_eq {d i : ℕ} (A B : Grid.Table) (hi : i < d) :
    residual d A B i = encode radix d (fun j => entry d A B i j -
      (if i = j then 10^33 else 0)) := by
  rw [residual, productRow_eq, encode_sub]
  congr 1
  simp only [encode_eq, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq, hi]

def check (d : ℕ) (A B : Grid.Table) : Bool :=
  allRows (fun i => test d (residual d A B i)) d

theorem defect {d : ℕ} {A B : Grid.Table} (hd : d ≤ 381)
    (ha : ∀ i j, |A i j| ≤ 2^71) (hb : ∀ i j, |B i j| ≤ 2^90)
    (h : check d A B = true) : checkDefect A B d = true := by
  simp only [checkDefect, allRows_iff, decide_eq_true_eq]
  intro i hi j hj
  have ht := allRows_sound h i hi
  change test d (residual d A B i) = true at ht
  rw [residual_eq A B hi] at ht
  rw [abs_sub_comm]
  refine test_sound ?_ ht hj
  intro k hk
  have he := entry_bound (k := d) (n := d) (i := i)
    (fun a _ => ha i a) (fun a _ b _ => hb a b) hk
  have hd' : (d:ℤ) ≤ 381 := by exact_mod_cast hd
  refine (abs_sub _ _).trans ?_
  refine (add_le_add he le_rfl).trans ?_
  split_ifs <;> norm_num <;> omega

end Erdos1045.Stationary.Grid.Packed
