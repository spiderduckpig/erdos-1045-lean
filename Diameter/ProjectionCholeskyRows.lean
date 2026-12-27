module

public import Diameter.ProjectionCholeskyQuick

/-!
# Packed row invariants for unsigned Cholesky updates
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Cholesky.Quick

open Packed

variable {n k i j : ℕ} {C : Table}

theorem U_eq : (U : ℤ) = unit := rfl
theorem B_eq : (B : ℤ) = base := rfl
theorem H_eq : (H : ℤ) = bias := rfl

theorem pack_eq (f : ℕ → ℕ) (n : ℕ) :
    (pack f n : ℤ) = encode base n (fun j => (f j:ℤ)) := by
  unfold encode
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [pack, sumZ, Nat.shiftLeft_eq, Nat.cast_add, ih, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, pow_mul, show (2:ℤ)^128 = base by decide]

theorem scale_ones (a n : ℕ) :
    (((a * ones n : ℕ)) : ℤ) = encode base n (fun _ => (a:ℤ)) := by
  rw [ones, Nat.cast_mul, pack_eq, ← encode_mul]
  simp only [Nat.cast_one, mul_one]

theorem advance_eq {V M x r : ℕ} {z : ℤ} (hz : 0 ≤ z)
    (h : (r:ℤ) / base + (x - (U:ℤ)) * (V - (M:ℤ)) = z) :
    (advance V M x r : ℤ) = z := by
  have h' : (↑(r/B + x*V + U*M : ℕ):ℤ) - ↑(x*M + U*V : ℕ) = z := by
    simp only [Nat.cast_add, Nat.cast_mul, Int.natCast_ediv, B_eq]
    rw [← h]
    ring
  have hle : x*M + U*V ≤ r/B + x*V + U*M := by omega
  rw [advance, Nat.cast_sub hle, h']

def Prefix (n : ℕ) (C : Table) (k : ℕ) : Prop :=
  ∀ t < k, Cholesky.good n C t = true

theorem Prefix.factor_bound (hp : Prefix n C k) (hi : i < n) (hj : j < k) :
    |factor n C i j| ≤ unit := by
  have ht := hp _ hj
  rw [Cholesky.good, Bool.and_eq_true] at ht
  have hv := of_decide_eq_true (allRows_sound ht.2 i hi)
  rw [factor, abs_le]
  unfold unit
  omega

theorem Prefix.digit (hp : Prefix n C k) (hn : n ≤ 256) (hk : k ≤ n) (hi : i < n) (hj : j < n) :
    unit * unit ≤ bias + dotZ k (factor n C) i j ∧ bias + dotZ k (factor n C) i j < base := by
  have hd : |dotZ k (factor n C) i j| ≤ (k:ℤ) * (unit * unit) :=
    entry_bound (A := factor n C) (B := fun a b => factor n C b a)
      (fun _ ht => hp.factor_bound hi ht)
      (fun _ ht _ hl => hp.factor_bound hl ht) hj
  rw [abs_le] at hd
  unfold unit base bias at *
  omega

def Synced (n : ℕ) (C : Table) (k : ℕ) : Prop :=
  ∀ i, k ≤ i → i < n → (rows n C k i:ℤ) =
    encode base (n-k) (fun t => bias + dotZ k (factor n C) i (k+t))

theorem synced_zero (n : ℕ) (C : Table) : Synced n C 0 := by
  intro i _ _
  simp only [rows, scale_ones, H_eq, Nat.sub_zero, dotZ, sumZ, add_zero]

theorem Synced.split (hs : Synced n C k) (hp : Prefix n C k) (hn : n ≤ 256)
    (hil : k ≤ i) (hi : i < n) :
    ((rows n C k i % B : ℕ):ℤ) =
      bias + dotZ k (factor n C) i k ∧
    (rows n C k i:ℤ) / base =
      encode base (n-(k+1)) (fun t => bias + dotZ k (factor n C) i (k+1+t)) := by
  have hk := hil.trans_lt hi
  have he := hs i hil hi
  rw [show n-k = n-(k+1)+1 by omega, encode_succ, add_zero] at he
  have hd := hp.digit hn hk.le hi hk
  have hl := (by decide : (0:ℤ) ≤ unit * unit).trans hd.1
  rw [Int.natCast_emod, B_eq, he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hl hd.2,
    Int.add_mul_ediv_left _ _ (by decide : base ≠ 0), Int.ediv_eq_zero_of_lt hl hd.2, zero_add]
  simp only [Nat.add_assoc, Nat.add_comm 1, and_self]

theorem Synced.entry (hs : Synced n C k) (hp : Prefix n C k) (hn : n ≤ 256)
    (hil : k ≤ i) (hi : i < n) :
    unit * unit ≤ ((rows n C k i % B : ℕ):ℤ) ∧
    residualAt C k (Cholesky.rows n C k) i =
      C i k * unit + bias - ((rows n C k i % B : ℕ):ℤ) := by
  have hk := hil.trans_lt hi
  rw [(hs.split hp hn hil hi).1]
  refine ⟨(hp.digit hn hk.le hi hk).1,?_⟩
  have hv (q : ℕ) (hq : q < n) :
      0 ≤ bias + dotZ k (factor n C) i q ∧ bias + dotZ k (factor n C) i q < base := by
    have hd := hp.digit hn hk.le hi hq
    exact ⟨(by decide : (0:ℤ) ≤ unit*unit).trans hd.1,hd.2⟩
  rw [residualAt, rows_eq, read_encode (by decide : 0 < base) hv k hk]
  ring

end Erdos1045.SecantMatrix.Cholesky.Quick
