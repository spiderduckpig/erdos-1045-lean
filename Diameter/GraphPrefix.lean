module

public import Diameter.SaturationBlocks
public import Mathlib.Algebra.BigOperators.Fin
import Diameter.BuildGroup0140

/-!
# Reading block boundaries from the list of lengths
-/

@[expose] public section

namespace Erdos1045.Sine.Blocks

variable {n : ℕ} (b : Blocks n)

theorem J_eq_take_sum (j : ℕ) (hj : j ≤ b.h) :
    b.J j = ((List.ofFn b.c).take j).sum := by
  induction j with
  | zero => simp [b.J_zero]
  | succ j ih =>
    have h : j < (List.ofFn b.c).length := by rw [List.length_ofFn]; exact hj
    rw [List.sum_take_succ _ _ h,← ih (by omega),List.getElem_ofFn,c]
    exact (Nat.add_sub_of_le (b.J_step _ hj).le).symm

theorem J_eq_take_of_word {w : List ℕ} (hc : List.ofFn b.c = w)
    (j : ℕ) (hj : j ≤ b.h) : b.J j = (w.take j).sum := by
  rw [b.J_eq_take_sum j hj,hc]

theorem word_length {w : List ℕ} (hc : List.ofFn b.c = w) : w.length = b.h := by
  rw [← hc,List.length_ofFn]

theorem word_sum {w : List ℕ} (hc : List.ofFn b.c = w) : w.sum = n := by
  rw [← hc,List.sum_ofFn,b.sum_c]

end Erdos1045.Sine.Blocks
