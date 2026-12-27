module

public import Diameter.GraphSlotValue
public import Diameter.GraphRemainder

/-!
# Expressing the closure differential in the free angle coordinates
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset

variable {d : ℕ}

def extend (y : Fin d → ℝ) (k : ℕ) : ℝ :=
  if hk : 0 < k ∧ k ≤ d then y ⟨k-1,by omega⟩ else 0

def extendComplex (y : Fin d → ℂ) (k : ℕ) : ℂ :=
  if hk : 0 < k ∧ k ≤ d then y ⟨k-1,by omega⟩ else 0

theorem extend_succ (y : Fin d → ℝ) (l : Fin d) : extend y (l.val+1) = y l := by
  simp [extend,l.isLt]

theorem extend_succ_complex (y : Fin d → ℂ) (l : Fin d) :
    extendComplex y (l.val+1) = y l := by
  simp [extendComplex,l.isLt]

def cornerVector (c : List ℕ) (t : ℕ → ℝ) {d : ℕ} (l : Fin d) : ℂ :=
  (Coeff.prefix c c.length (l.val+1) : ℂ) * ray (t (l.val+1))

theorem prefix_cast (c : List ℕ) (j i : ℕ) :
    (Coeff.prefix c j i : ℂ) =
      ∑ k ∈ range j, if (c.take k).sum = i then (-1:ℂ)^k else 0 := by
  induction j with
  | zero => simp [Coeff.prefix]
  | succ j ih =>
    rw [Coeff.prefix,sum_range_succ,Int.cast_add,ih,Int.cast_mul,Int.cast_pow,
      Int.cast_neg,Int.cast_one,Coeff.unit,Coeff.start]
    split <;> simp

theorem corner_pick (u : ℂ) (t : ℕ → ℝ) (y : Fin d → ℂ) (k : ℕ) :
    (∑ l : Fin d, (if k = l.val+1 then u else 0) * ray (t (l.val+1)) * y l) =
      u * ray (t k) * extendComplex y k := by
  by_cases h : 0 < k ∧ k ≤ d
  · let l : Fin d := ⟨k-1,by omega⟩
    have hl : k = l.val+1 := by simp only [l,Nat.sub_add_cancel h.1]
    rw [sum_eq_single l,hl,extend_succ_complex,ite_eq_left rfl]
    · intro i _ hne
      rw [ite_eq_right (show k ≠ i.val + 1 by
        intro he
        exact hne (Fin.ext (by omega))),zero_mul,zero_mul]
    simp
  rw [extendComplex,dite_eq_right h,mul_zero]
  refine sum_eq_zero fun l _ => ?_
  rw [ite_eq_right (show k ≠ l.val+1 by omega),zero_mul,zero_mul]

theorem corner_sum (c : List ℕ) (t : ℕ → ℝ) (y : Fin d → ℂ) :
    (∑ j ∈ range c.length, (-1:ℂ)^j * ray (t ((c.take j).sum)) *
      extendComplex y ((c.take j).sum)) = ∑ l, cornerVector c t l * y l := by
  simp only [cornerVector,prefix_cast,sum_mul]
  rw [sum_comm (s := univ)]
  exact sum_congr rfl fun _ _ => (corner_pick _ _ _ _).symm

theorem corner_dot (c : List ℕ) (t : ℕ → ℝ) (y : Fin d → ℝ) :
    (∑ j ∈ range c.length, (-1:ℂ)^j * ray (t ((c.take j).sum)) *
      (extend y ((c.take j).sum) : ℂ)) = ∑ l, cornerVector c t l * (y l : ℂ) := by
  have he (k : ℕ) : (extend y k : ℂ) = extendComplex (fun l => (y l : ℂ)) k := by
    unfold extend extendComplex
    split <;> simp
  simp only [he]
  exact corner_sum _ _ _

namespace Chart

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} (p : Chart z) {c : List ℕ}

theorem norm_prefix_le (hc : List.ofFn p.c = c) (i : ℕ) :
    ‖(Coeff.prefix c c.length i : ℂ)‖ ≤ 1 := by
  rw [prefix_cast,p.word_length hc]
  by_cases h : ∃ j, j < p.h ∧ p.J j = i
  · obtain ⟨j,hj,he⟩ := h
    rw [sum_eq_single j]
    · simp [← p.J_eq_take_of_word hc j hj.le,he]
    · intro k hk hne
      have hkl := mem_range.mp hk
      rw [← p.J_eq_take_of_word hc _ hkl.le,← he,ite_eq_right]
      rcases lt_or_gt_of_ne hne with h'|h'
      · exact (p.J_lt h' hj.le).ne
      exact (p.J_lt h' hkl.le).ne'
    exact fun hn => (hn (mem_range.mpr hj)).elim
  rw [sum_eq_zero]
  · simp
  intro j hj
  have hj' := mem_range.mp hj
  rw [← p.J_eq_take_of_word hc _ hj'.le,ite_eq_right (fun he => h ⟨j,hj',he⟩)]

theorem cornerVector_le (hc : List.ofFn p.c = c) (t : ℕ → ℝ) (l : Fin d) :
    ‖cornerVector c t l‖ ≤ 1 := by
  rw [cornerVector,norm_mul,norm_ray,mul_one]
  exact p.norm_prefix_le hc _

end Chart

end Erdos1045.Sine
