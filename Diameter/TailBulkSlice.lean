module

public import Diameter.Defs
public import Diameter.TailBulkScaled
import Diameter.BuildAfterMatrixJointLayout

@[expose] public section

namespace Erdos1045.Stationary.Grid.Bulk

open SecantMatrix SecantMatrix.Packed
open Finset

/-- Bounds on a rectangle of the residual of a square product. -/
def Rect (M N : Table) (d lo hi l r : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∀ j, l ≤ j → j < r →
    |(if i = j then 10^33 else 0) - dot M N d i j| ≤ 10^28

namespace Rect

variable {M N : Table} {d lo hi l r m : ℕ}

theorem cols (h₁ : Rect M N d lo hi l m) (h₂ : Rect M N d lo hi m r) :
    Rect M N d lo hi l r := by
  intro i ha hb j hc hd
  exact if h : j < m then h₁ i ha hb j hc h else h₂ i ha hb j (le_of_not_gt h) hd

theorem rows (h₁ : Rect M N d lo m l r) (h₂ : Rect M N d m hi l r) :
    Rect M N d lo hi l r := by
  intro i ha hb j hc hd
  exact if h : i < m then h₁ i ha h j hc hd else h₂ i (le_of_not_gt h) hb j hc hd

theorem finish (h : Rect M N d 0 d 0 d) : checkDefect M N d = true := by
  simp only [checkDefect, allRows_iff, decide_eq_true_eq]
  exact fun i hi j hj => h i (Nat.zero_le _) hi j (Nat.zero_le _) hj

end Rect

def pick (w : ℕ) (A : ℕ → ℕ) (i j : ℕ) : ℕ :=
  if i ≤ j then digit (w+1) (A j) i else digit (w+1) (A i) j

theorem pick_cast (w : ℕ) (A : ℕ → ℕ) (i j : ℕ) :
    (pick w A i j : ℤ) = Packed.triangle w A i j + (2:ℤ)^w := by
  rw [← raw_cast, raw, pick]
  split
  · rename_i h
    rw [max_eq_right h, min_eq_left h]
  · rename_i h
    rw [max_eq_left (le_of_not_ge h), min_eq_right (le_of_not_ge h)]

def sectionRow (v l c : ℕ) (B : ℕ → ℕ) (k : ℕ) : ℕ :=
  accumulate c (fun j => pick v B k (l+j) <<< (192*j))

theorem sectionRow_cast (v l c : ℕ) (B : ℕ → ℕ) (k : ℕ) :
    (sectionRow v l c B k : ℤ) =
      encode Packed.radix c (fun j => Packed.triangle v B k (l+j)) + baseline v c := by
  rw [sectionRow, accumulate_cast, baseline, ← encode_add, encode, sumZ_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.shiftLeft_eq, Nat.cast_mul, pick_cast, Nat.cast_pow, Nat.cast_ofNat,
    pow_mul, Packed.radix]

def sectionProduct (u v d l c : ℕ) (A B : ℕ → ℕ) (i : ℕ) : ℤ :=
  (accumulate d (fun k => pick u A i k * sectionRow v l c B k) : ℤ) -
    2^u * (accumulate d (sectionRow v l c B) : ℤ) -
    ((accumulate d (pick u A i) : ℤ) - d * 2^u) * baseline v c

theorem sectionProduct_eq (u v d l c : ℕ) (A B : ℕ → ℕ) (i : ℕ) :
    sectionProduct u v d l c A B i = productRow d (Packed.triangle u A)
      (fun k => encode Packed.radix c (fun j => Packed.triangle v B k (l+j))) i := by
  have hs : (accumulate d (pick u A i) : ℤ) - d * 2^u =
      ∑ k : Fin d, Packed.triangle u A i k.val := by
    rw [accumulate_cast]
    simp only [pick_cast, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, add_sub_cancel_right]
  rw [sectionProduct, hs, accumulate_cast, accumulate_cast, productRow, sumZ_eq, mul_sum, sum_mul,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_mul, pick_cast, sectionRow_cast]
  ring

theorem scaled_section (s t : ℤ) (u v d l c : ℕ) (A B : ℕ → ℕ) (i : ℕ) :
    s * t * sectionProduct u v d l c A B i =
      encode Packed.radix c (fun j => dot (scaled s u A) (scaled t v B) d i (l+j)) := by
  let V : Table := fun k j => scaled t v B k (l+j)
  change _ = encode Packed.radix c (entry d (scaled s u A) V i)
  rw [← productRow_eq, sectionProduct_eq]
  simp only [productRow, sumZ_eq, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [show V k.val = fun j => t * Packed.triangle v B k.val (l+j) from rfl,
    encode_mul, scaled]
  ring

def diagonal (l c i : ℕ) : ℤ :=
  if l ≤ i ∧ i < l+c then 10^33 * Packed.radix^(i-l) else 0

theorem diagonal_eq (l c i : ℕ) :
    diagonal l c i = encode Packed.radix c (fun j => if i = l+j then 10^33 else 0) := by
  rw [diagonal, encode_eq]
  by_cases hl : l ≤ i
  · have he (j : ℕ) : i = l+j ↔ i-l = j := by omega
    simp only [he, ite_mul, zero_mul, Finset.sum_ite_eq, mem_range]
    simp only [show (l ≤ i ∧ i < l+c) ↔ i-l < c by omega]
  · have he (j : ℕ) : i ≠ l+j := by omega
    simp [hl, he]

def sectionTest (s t : ℤ) (u v d l c : ℕ) (A B : ℕ → ℕ) (i : ℕ) : Bool :=
  Packed.test c (s*t*sectionProduct u v d l c A B i - diagonal l c i)

theorem entry_correct {s t : ℤ} {u v d l c : ℕ} {A B : ℕ → ℕ} {i j : ℕ}
    (hd : d ≤ 381) (hu : |s| * (2:ℤ)^u ≤ 2^71) (hv : |t| * (2:ℤ)^v ≤ 2^90)
    (h : sectionTest s t u v d l c A B i = true) (hj : j < c) :
    |(if i = l+j then 10^33 else 0) - dot (scaled s u A) (scaled t v B) d i (l+j)| ≤ 10^28 := by
  rw [sectionTest, scaled_section, diagonal_eq, ← encode_sub] at h
  rw [abs_sub_comm]
  refine Packed.test_sound ?_ h hj
  intro k hk
  have he := entry_bound (k := d) (n := c) (i := i)
    (A := scaled s u A) (B := fun a b => scaled t v B a (l+b))
    (fun a _ => bounded A hu i a) (fun a _ b _ => bounded B hv a (l+b)) hk
  have hd' : (d:ℤ) ≤ 381 := by exact_mod_cast hd
  refine (abs_sub _ _).trans ?_
  refine (add_le_add he le_rfl).trans ?_
  split_ifs <;> norm_num <;> omega

def block (s t : ℤ) (u v d lo hi l r : ℕ) (A B : ℕ → ℕ) : Bool :=
  allRows (fun k => sectionTest s t u v d l (r-l) A B (lo+k)) (hi-lo)

theorem checked {s t : ℤ} {u v d lo hi l r : ℕ} {A B : ℕ → ℕ}
    (hd : d ≤ 381) (hu : |s| * (2:ℤ)^u ≤ 2^71) (hv : |t| * (2:ℤ)^v ≤ 2^90)
    (h : block s t u v d lo hi l r A B = true) :
    Rect (scaled s u A) (scaled t v B) d lo hi l r := by
  intro i hi₁ hi₂ j hj₁ hj₂
  have h₀ : sectionTest s t u v d l (r-l) A B (lo+(i-lo)) = true :=
    allRows_sound h (i-lo) (by omega)
  rw [Nat.add_sub_of_le hi₁] at h₀
  have hh := entry_correct hd hu hv h₀ (show j-l < r-l by omega)
  rwa [Nat.add_sub_of_le hj₁] at hh

end Erdos1045.Stationary.Grid.Bulk
