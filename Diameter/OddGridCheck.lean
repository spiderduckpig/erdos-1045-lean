module

public import Diameter.Defs
public import Diameter.OddGrid

@[expose] public section

namespace Erdos1045.OddCase.Grid

open Finset Perimeter

/-- Integer sum over a half-open interval. -/
def span (a : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if a ≤ k then span a f k + f k else 0

theorem span_eq (a b : ℕ) (f : ℕ → ℕ) :
    span a f b = ∑ k ∈ Ico a b, f k := by
  induction b with
  | zero => simp [span]
  | succ k ih =>
    by_cases h : a ≤ k
    · rw [span, ite_eq_left h, ih, sum_Ico_succ_top h]
    · rw [span, ite_eq_right h, Ico_eq_empty_of_le (by omega : k+1 ≤ a), sum_empty]

def denom (n : ℕ) : ℕ := 100 * n

def numer (n : ℕ) : ℕ :=
  if n % 4 = 3 then 150 * n + 650
  else if n % 4 = 0 ∧ n ≤ 256 then 143 * n else 150 * n

def quoteNum (n j : ℕ) := priceNum ((4096 * j + n - 1) / n)

def Z (w k : ℕ) : ℕ :=
  span 1 (fun j => sl w j * sl w (k-j)) k

def U (n w j : ℕ) : ℕ :=
  span (j+1) (fun k => mass w k * su w (k-j) * cu w (k-j)) (n/4+1)

def T (n w j : ℕ) : ℕ :=
  span (j+1) (fun k => mass w k * su w (k-j) ^ 2 * quoteNum n (k-j)) (n/4+1)

def capacity (n w k : ℕ) : Prop :=
  2 * (denom n * D ^ 5 + numer n * su w k ^ 2 * D ^ 3 +
    denom n * su w k ^ 2 * U n w k) ≤
    denom n * mass w k * sl w k * Z w k * D

instance (n w k : ℕ) : Decidable (capacity n w k) := by
  unfold capacity
  infer_instance

def limit (n j : ℕ) : ℕ := if j = 1 ∧ n % 2 = 0 then 67 else 100

def cost (n w j : ℕ) : Prop :=
  100 * (3 * denom n * su w j ^ 2 * T n w j +
    numer n * su w j * (2 * D + su w j) * D ^ 4) <
    limit n j * (3 * denom n * D ^ 6)

instance (n w j : ℕ) : Decidable (cost n w j) := by
  unfold cost
  infer_instance

def check (n w : ℕ) : Bool :=
  angles n w &&
  QI.allN (fun i => decide (capacity n w (i+2))) (n/4 - 1) &&
  QI.allN (fun i => decide (cost n w (i+1))) (n/4)

theorem check_spec {n w : ℕ} (h : check n w = true) :
    (∀ j ∈ Icc 1 (n/4), Bounds n w j) ∧
    (∀ k ∈ Icc 2 (n/4), capacity n w k) ∧
    (∀ j ∈ Icc 1 (n/4), cost n w j) := by
  simp only [check, Bool.and_eq_true, QI.allN_iff, decide_eq_true_eq] at h
  refine ⟨fun j hj => angles_sound h.1.1 (mem_Icc.mp hj).1 (mem_Icc.mp hj).2, ?_, ?_⟩
  · intro k hk
    have := mem_Icc.mp hk
    simpa only [Nat.sub_add_cancel this.1] using h.1.2 (k-2) (by omega)
  · intro j hj
    have := mem_Icc.mp hj
    simpa only [Nat.sub_add_cancel this.1] using h.2 (j-1) (by omega)

end Erdos1045.OddCase.Grid
