module

public import Diameter.Defs
public import Diameter.TailBulk
import Diameter.BuildGroup0010

@[expose] public section

namespace Erdos1045.Stationary.Grid.Bulk

open SecantMatrix SecantMatrix.Packed
open Finset

def scaled (s : ℤ) (w : ℕ) (A : ℕ → ℕ) : Table :=
  fun i j => s * Packed.triangle w A i j

theorem symm (s : ℤ) (w : ℕ) (A : ℕ → ℕ) (i j : ℕ) :
    scaled s w A i j = scaled s w A j i := by
  rw [scaled, scaled, Packed.triangle, Packed.triangle, max_comm, min_comm]

theorem bounded {s : ℤ} {w : ℕ} {b : ℤ} (A : ℕ → ℕ)
    (h : |s| * (2:ℤ)^w ≤ b) (i j : ℕ) : |scaled s w A i j| ≤ b := by
  rw [scaled, abs_mul]
  exact (mul_le_mul_of_nonneg_left (Packed.signed_bound _ _ _) (abs_nonneg _)).trans h

theorem norm {s : ℤ} {w d : ℕ} {A : ℕ → ℕ}
    (hs : |s| * (2:ℤ)^w ≤ 2^71) (hd : d ≤ 381) :
    checkNorm (scaled s w A) d = true := by
  rw [checkNorm, allRows_iff]
  intro i _
  apply decide_eq_true
  rw [sumZ_eq]
  refine (Finset.sum_le_sum fun j _ => bounded A hs i j.val).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd' : (d:ℤ) ≤ 381 := by exact_mod_cast hd
  exact (mul_le_mul_of_nonneg_right hd' (by norm_num : (0:ℤ) ≤ 2^71)).trans (by norm_num)

def scaledCheck (s t : ℤ) (u v d : ℕ) (A B : ℕ → ℕ) : Bool :=
  allRows (fun i => Packed.test d (s * t * contract u v d A B i - 10^33 * Packed.radix^i)) d

theorem scaled_row (s t : ℤ) (u v d : ℕ) (A B : ℕ → ℕ) (i : ℕ) :
    Packed.residual d (scaled s u A) (scaled t v B) i =
      s * t * contract u v d A B i - 10^33 * Packed.radix^i := by
  rw [Packed.residual, contract_eq]
  congr 1
  simp only [productRow, sumZ_eq, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [show scaled t v B k.val = fun j => t * Packed.triangle v B k.val j from rfl,
    encode_mul, scaled]
  ring

theorem scaled_defect {s t : ℤ} {u v d : ℕ} {A B : ℕ → ℕ}
    (hd : d ≤ 381) (hu : |s| * (2:ℤ)^u ≤ 2^71) (hv : |t| * (2:ℤ)^v ≤ 2^90)
    (h : scaledCheck s t u v d A B = true) :
    checkDefect (scaled s u A) (scaled t v B) d = true := by
  apply Packed.defect hd (bounded A hu) (bounded B hv)
  simpa only [Packed.check, scaled_row, scaledCheck] using h

end Erdos1045.Stationary.Grid.Bulk
