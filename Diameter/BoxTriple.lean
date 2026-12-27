module

public import Diameter.Defs
public import Diameter.BoxCycle
import Diameter.BuildAfterBoxPrices

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Word Finset
open scoped Fin.NatCast

variable {m : ℕ} [NeZero m]

/-- Kernel mass from distance zero through distance a, including both endpoints. -/
def kernelPrefix (m a : ℕ) : ℝ := ∑ k ∈ range (a + 1), kernel (2 * m) k

theorem kernel_sub_half (j : ℤ) : kernel (2 * m) (j - m) = -kernel (2 * m) j := by
  have h := kernel_antiperiodic (NeZero.pos m) (j - m)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

theorem kernel_reflect (j : ℤ) : kernel (2 * m) ((m : ℤ) - j) = -kernel (2 * m) j := by
  rw [← neg_sub, kernel_neg, kernel_sub_half]

theorem kernel_inner_zero (m : ℕ) [NeZero m] :
    ∑ k ∈ range (m - 1), kernel (2 * m) ((k : ℤ) + 1) = 0 := by
  let F : ℕ → ℝ := fun k => kernel (2 * m) ((k : ℤ) + 1)
  have h : (∑ k ∈ range (m - 1), F k) = -∑ k ∈ range (m - 1), F k := by
    rw [← sum_neg_distrib]
    calc
      _ = ∑ k ∈ range (m - 1), F (m - 1 - 1 - k) := (sum_range_reflect F _).symm
      _ = _ := by
        refine sum_congr rfl fun k hk => ?_
        have hk' := mem_range.mp hk
        dsimp only [F]
        rw [show (↑(m - 1 - 1 - k) : ℤ) + 1 = (m : ℤ) - ((k : ℤ) + 1) by omega,
          kernel_reflect]
  change (∑ k ∈ range (m - 1), F k) = 0
  linarith

theorem kernel_half_sum (a : ℕ) :
    ∑ k ∈ range m, kernel (2 * m) ((a : ℤ) - k) =
      2 * kernelPrefix m a - kernel (2 * m) 0 := by
  have hm := NeZero.pos m
  induction a with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, kernel_neg]
    rw [show range m = range (m - 1 + 1) by congr 1; omega,
      sum_range_succ' (fun k => kernel (2 * m) k)]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, kernel_inner_zero, kernelPrefix,
      zero_add, range_one, sum_singleton]
    ring
  | succ a ih =>
    let F : ℕ → ℝ := fun k => kernel (2 * m) ((↑(a + 1) : ℤ) - k)
    have h := sum_range_succ' F m
    rw [sum_range_succ] at h
    have h₁ : ∑ k ∈ range m, F (k + 1) = 2 * kernelPrefix m a - kernel (2 * m) 0 := by
      rw [← ih]
      refine sum_congr rfl fun k _ => ?_
      dsimp only [F]
      congr 1
      omega
    have h₂ : F m = -kernel (2 * m) (↑(a + 1) : ℤ) := kernel_sub_half _
    have h₃ : F 0 = kernel (2 * m) (↑(a + 1) : ℤ) := by simp [F]
    rw [h₁, h₂, h₃] at h
    have h₄ : kernelPrefix m (a + 1) = kernelPrefix m a + kernel (2 * m) (↑(a + 1) : ℤ) :=
      sum_range_succ (fun k => kernel (2 * m) k) _
    change (∑ k ∈ range m, F k) = 2 * kernelPrefix m (a + 1) - kernel (2 * m) 0
    rw [h₄]
    linarith

theorem run_sum {a b m : ℕ} (h : a + b ≤ m) (F : ℕ → ℝ) (A : ℝ) :
    ∑ k ∈ range m, F k * (if run a b k then A else -A) =
      A * (∑ k ∈ range m, F k) - 2 * A * ∑ k ∈ range b, F (a + k) := by
  rw [show m = a + b + (m - (a + b)) by omega]
  rw [sum_range_add, sum_range_add _ a b, sum_range_add F, sum_range_add F a b]
  have h₁ : ∑ k ∈ range a, F k * (if run a b k then A else -A) = A * ∑ k ∈ range a, F k := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    simp [run, mem_range.mp hk, mul_comm]
  have h₂ : ∑ k ∈ range b, F (a + k) * (if run a b (a + k) then A else -A) =
      -A * ∑ k ∈ range b, F (a + k) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    simp [run, mul_comm, hk'.not_ge]
  have h₃ : ∑ k ∈ range (m - (a + b)), F (a + b + k) *
        (if run a b (a + b + k) then A else -A) =
      A * ∑ k ∈ range (m - (a + b)), F (a + b + k) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp [run, mul_comm]
  rw [h₁, h₂, h₃]
  ring

theorem triple_T {a b : ℕ} (hab : a + (b + 1) ≤ m) :
    ((2 * m : ℕ) : ℝ) * T (field (triple m a (b + 1))) (a : Fin (2 * m)) =
      4 * amplitude (2 * m) * (2 * kernelPrefix m a - kernel (2 * m) 0 - 2 * kernelPrefix m b) := by
  rw [n_mul_T _ (field_half (anti_triple m _ _)), Fin.val_natCast,
    Nat.mod_eq_of_lt (show a < 2 * m by omega)]
  let F : ℕ → ℝ := fun k => kernel (2 * m) ((a : ℤ) - k)
  have h : ∑ k ∈ range m, F k * field (triple m a (b + 1)) (k : Fin (2 * m)) =
      ∑ k ∈ range m, F k *
        (if run a (b + 1) k then amplitude (2 * m) else -amplitude (2 * m)) := by
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    simp [field, triple, extend, Nat.mod_eq_of_lt (show k < 2 * m by omega), hk']
  have h₁ : (∑ k ∈ range (b + 1), F (a + k)) = kernelPrefix m b := by
    unfold kernelPrefix
    refine sum_congr rfl fun k _ => ?_
    dsimp only [F]
    rw [show (a : ℤ) - (↑(a + k) : ℤ) = -(k : ℤ) by omega, kernel_neg]
  have h₂ : ∑ k ∈ range m, F k = 2 * kernelPrefix m a - kernel (2 * m) 0 :=
    kernel_half_sum a
  rw [h, run_sum hab, h₁, h₂]
  ring

end Erdos1045.Box
