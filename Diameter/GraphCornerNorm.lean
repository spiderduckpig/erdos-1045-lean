module

public import Diameter.GraphCorners
public import Diameter.GraphLinear

/-!
# The closure defect for the difference of two exact angle lists
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Chart

open Finset

variable {d : ℕ} {z w : Fin (d+1) → ℂ} {c : List ℕ}
  (p : Chart z) (s : Seed w c)

def cornerShift (p : Chart z) (s : Seed w c) (l : Fin d) : ℝ :=
  p.t (l.val+1) - s.t (l.val+1)

theorem corner_closure (hc : List.ofFn p.c = c) :
    (∑ l : Fin d, cornerVector c s.t l * ray (p.cornerShift s l)) =
      ∑ l : Fin d, cornerVector c s.t l := by
  let y (l : Fin d) := ray (p.cornerShift s l) - 1
  have he {k : ℕ} (hk : k < d+1) : extendComplex y k = ray (p.t k - s.t k) - 1 := by
    cases k with
    | zero => simp [extendComplex,p.t_zero,s.t_zero,ray]
    | succ k =>
      have h := extend_succ_complex y ⟨k,by omega⟩
      exact h
  have hp : (∑ j ∈ range c.length, (-1:ℂ)^j * ray (p.t ((c.take j).sum))) = 0 := by
    rw [p.word_length hc]
    refine Eq.trans (sum_congr rfl ?_) p.closure
    intro j hj
    rw [← p.J_eq_take_of_word hc _ (mem_range.mp hj).le]
    rfl
  have hzero : (∑ l : Fin d, cornerVector c s.t l * y l) = 0 := by
    rw [← corner_sum]
    have hv : (∑ j ∈ range c.length, (-1:ℂ)^j * ray (p.t ((c.take j).sum))) -
        (∑ j ∈ range c.length, (-1:ℂ)^j * ray (s.t ((c.take j).sum))) = 0 := by
      rw [hp,s.closure,sub_self]
    rw [← sum_sub_distrib] at hv
    refine Eq.trans (sum_congr rfl ?_) hv
    intro j hj
    have hj' := mem_range.mp hj
    rw [p.word_length hc] at hj'
    rw [← p.J_eq_take_of_word hc j hj'.le,he (p.J_lt_n hj'),mul_sub,mul_one,mul_assoc,
      ← ray_add,add_sub_cancel]
  simpa only [y,mul_sub,mul_one,sum_sub_distrib,sub_eq_zero] using hzero

theorem corner_norm (hc : List.ofFn p.c = c) :
    ‖∑ l : Fin d, cornerVector c s.t l * ((p.t (l.val+1) - s.t (l.val+1) : ℝ) : ℂ)‖ ≤
      (∑ l : Fin d, (p.t (l.val+1) - s.t (l.val+1))^2)/2 :=
  norm_remainder (cornerVector c s.t) (p.cornerShift s) (p.cornerVector_le hc s.t)
    (p.corner_closure s hc)

theorem corner_linear (hc : List.ofFn p.c = c) (g : Fin d → ℝ) (i j : Fin d)
    {a b : ℝ} (hb : 0 < b)
    (hd : b ≤ |planeDet (cornerVector c s.t i) (cornerVector c s.t j)|)
    (hi : |g i| ≤ a) (hj : |g j| ≤ a)
    (hvi : ‖cornerVector c s.t i‖ = 1) (hvj : ‖cornerVector c s.t j‖ = 1)
    (hg : ∀ y : Fin d → ℝ, (∑ l, cornerVector c s.t l * (y l : ℂ)) = 0 → dot g y = 0) :
    |dot g (p.cornerShift s)| ≤ (a/b) * ∑ l : Fin d, (p.cornerShift s l)^2 := by
  have ha := (abs_nonneg _).trans hi
  refine (linear_abs_bound _ g (p.cornerShift s) i j hb hd hi hj hvi hvj hg).trans ?_
  have hm := mul_le_mul_of_nonneg_left (p.corner_norm s hc)
    (by positivity : 0 ≤ 2*a/b)
  apply hm.trans
  unfold cornerShift
  ring_nf
  exact le_rfl

end Erdos1045.Sine.Chart
