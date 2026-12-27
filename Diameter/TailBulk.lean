module

public import Diameter.Defs
public import Diameter.StationaryPacked
import Diameter.BuildAfterSecantFamily12

@[expose] public section

namespace Erdos1045.Stationary.Grid.Bulk

open SecantMatrix SecantMatrix.Packed
open Finset

def accumulate (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + f i) n

theorem accumulate_cast (n : ℕ) (f : ℕ → ℕ) :
    (accumulate n f : ℤ) = ∑ i : Fin n, (f i.val : ℤ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (f j : ℤ))]
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    change ((accumulate n f + f n : ℕ) : ℤ) = _
    rw [Nat.cast_add, ih, sum_range_succ]

def raw (w : ℕ) (A : ℕ → ℕ) (i j : ℕ) : ℕ :=
  digit (w + 1) (A (max i j)) (min i j)

theorem raw_cast (w : ℕ) (A : ℕ → ℕ) (i j : ℕ) :
    (raw w A i j : ℤ) = Packed.triangle w A i j + (2:ℤ)^w := by
  simp [raw, Packed.triangle, signedDigit]

def row (w d : ℕ) (B : ℕ → ℕ) (k : ℕ) : ℕ :=
  accumulate d (fun j => raw w B k j <<< (192*j))

def baseline (w d : ℕ) : ℤ :=
  encode Packed.radix d (fun _ => (2:ℤ)^w)

theorem row_cast (w d : ℕ) (B : ℕ → ℕ) (k : ℕ) :
    (row w d B k : ℤ) =
      encode Packed.radix d (Packed.triangle w B k) + baseline w d := by
  rw [row, accumulate_cast, baseline, ← encode_add, encode, sumZ_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.shiftLeft_eq, Nat.cast_mul, raw_cast, Nat.cast_pow, Nat.cast_ofNat,
    pow_mul, Packed.radix]

def contract (u v d : ℕ) (A B : ℕ → ℕ) (i : ℕ) : ℤ :=
  (accumulate d (fun k => raw u A i k * row v d B k) : ℤ) -
    2^u * (accumulate d (row v d B) : ℤ) -
    ((accumulate d (raw u A i) : ℤ) - d * 2^u) * baseline v d

theorem contract_eq (u v d : ℕ) (A B : ℕ → ℕ) (i : ℕ) :
    contract u v d A B i = productRow d (Packed.triangle u A)
      (fun k => encode Packed.radix d (Packed.triangle v B k)) i := by
  have hs : (accumulate d (raw u A i) : ℤ) - d * 2^u =
      ∑ k : Fin d, Packed.triangle u A i k.val := by
    rw [accumulate_cast]
    simp only [raw_cast, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, add_sub_cancel_right]
  rw [contract, hs, accumulate_cast, accumulate_cast, productRow, sumZ_eq, mul_sum, sum_mul,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_mul, raw_cast, row_cast]
  ring

def check (u v d : ℕ) (A B : ℕ → ℕ) : Bool :=
  allRows (fun i => Packed.test d (contract u v d A B i - 10^33 * Packed.radix^i)) d

theorem defect {u v d : ℕ} {A B : ℕ → ℕ}
    (hd : d ≤ 381) (hu : u ≤ 71) (hv : v ≤ 90)
    (h : check u v d A B = true) :
    checkDefect (Packed.triangle u A) (Packed.triangle v B) d = true := by
  apply Packed.defect hd (Packed.triangle_bound A hu) (Packed.triangle_bound B hv)
  simpa only [Packed.check, Packed.residual, check, contract_eq] using h

end Erdos1045.Stationary.Grid.Bulk
