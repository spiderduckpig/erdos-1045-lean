module

public import Diameter.ProjectionPSDCheck
public import Diameter.ConeDualPrices
import Diameter.BuildGroup0238

/-!
# Error bounds for the integer cone matrix test
-/

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

open Finset Perimeter

variable {n h : ℕ}

theorem all_ok {f : ℕ → Bool} {m : ℕ} (hf : all f m = true) :
    ∀ k, 1 ≤ k → k ≤ m → f k = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [all, Bool.and_eq_true] at hf
    intro k hk hk'
    rcases hk'.eq_or_lt with rfl | hh
    · exact hf.2
    · exact ih hf.1 k hk (by omega)

theorem all_layers {f : ℕ → Bool} (hf : all f (n/2) = true) :
    ∀ k ∈ layers n, f k = true := by
  intro k hk
  exact all_ok hf k (mem_layers.mp hk).1 (mem_layers.mp hk).2

theorem total_eq (f : ℕ → ℤ) (m : ℕ) : total f m = ∑ i ∈ Ioc 0 m, f i := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [total,ih,sum_Ioc_succ_top (Nat.zero_le m)]

theorem total_layers (f : ℕ → ℤ) (n : ℕ) : total f (n/2) = ∑ i ∈ layers n, f i := by
  rw [total_eq, show layers n = Ioc 0 (n/2) by
    ext i; rw [mem_layers, mem_Ioc]]

def Near (e x : ℝ) (N : ℤ) : Prop := |10^61*x-(N:ℝ)| ≤ e

def Price (x : ℝ) (N : ℤ) : Prop := |10^13*x-(N:ℝ)| ≤ 3 ∧ bounded N = true

def Factor (x : ℝ) (N : ℤ) : Prop := |10^24*x-(N:ℝ)| ≤ 1 ∧ small N = true

theorem bounded_le {v : ℤ} (hv : bounded v = true) : |(v:ℝ)| ≤ 10^22 := by
  have h := of_decide_eq_true hv
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast h

theorem small_le {v : ℤ} (hv : small v = true) : |(v:ℝ)| ≤ 3*10^24 := by
  have h := of_decide_eq_true hv
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast h

theorem Price.exact {v : ℤ} (hv : bounded v = true) : Price ((v:ℝ)/10^13) v := by
  refine ⟨?_,hv⟩
  rw [mul_div_cancel₀ _ (by norm_num : (10:ℝ)^13 ≠ 0), sub_self, abs_zero]
  norm_num

theorem Factor.one : Factor 1 (10^24) := by
  refine ⟨by norm_num,?_⟩
  decide

theorem Factor.le {x : ℝ} {N : ℤ} (ha : Factor x N) : |10^24*x| ≤ 4*10^24 := by
  have h := abs_add_le (10^24*x-(N:ℝ)) (N:ℝ)
  rw [sub_add_cancel] at h
  linarith only [h,ha.1,small_le ha.2]

private theorem err_mul {x y X Y a b u v : ℝ} (hx : |x-X| ≤ a) (hy : |y-Y| ≤ b)
    (hX : |X| ≤ u) (hY : |y| ≤ v) : |x*y-X*Y| ≤ a*v+u*b := by
  rw [show x*y-X*Y = (x-X)*y + X*(y-Y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hx hY (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hX hy (abs_nonneg _) ((abs_nonneg _).trans hX))

theorem term {x a b : ℝ} {X A B : ℤ} (hx : Price x X) (ha : Factor a A) (hb : Factor b B) :
    Near (10^50) (x*a*b) (X*A*B) := by
  have h₁ := err_mul hx.1 ha.1 (bounded_le hx.2) ha.le
  have h₂ : |(X:ℝ)*A| ≤ 10^22 * (3*10^24) := by
    rw [abs_mul]
    exact mul_le_mul (bounded_le hx.2) (small_le ha.2) (abs_nonneg _) (by positivity)
  have h₃ := err_mul h₁ hb.1 h₂ hb.le
  unfold Near
  rw [Int.cast_mul, Int.cast_mul, show (10:ℝ)^61*(x*a*b) =
    (10^13*x)*(10^24*a)*(10^24*b) by ring]
  exact h₃.trans (by norm_num)

theorem term_sq {x a : ℝ} {X A : ℤ} (hx : Price x X) (ha : Factor a A) :
    Near (10^50) (x*a^2) (X*A^2) := by
  rw [sq,sq,← mul_assoc,← mul_assoc]
  exact term hx ha ha

namespace Near

variable {e f x y : ℝ} {X Y : ℤ}

theorem add (ha : Near e x X) (hb : Near f y Y) : Near (e+f) (x+y) (X+Y) := by
  unfold Near
  rw [Int.cast_add, mul_add, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem sub (ha : Near e x X) (hb : Near f y Y) : Near (e+f) (x-y) (X-Y) := by
  unfold Near
  rw [Int.cast_sub, mul_sub, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add ha hb)

theorem twice (ha : Near e x X) : Near (2*e) (2*x) (2*X) := by
  rw [two_mul,two_mul,two_mul]
  exact ha.add ha

theorem enlarge (ha : Near e x X) (he : e ≤ f) : Near f x X := le_trans ha he

theorem sum {g : ℕ → ℝ} {G : ℕ → ℤ} (hn : n ≤ 126) (he : 0 ≤ e)
    (h : ∀ k ∈ layers n, Near e (g k) (G k)) :
    Near (63*e) (∑ k ∈ layers n, g k) (total G (n/2)) := by
  have hs : ((layers n).card:ℝ) ≤ 63 := by
    rw [layers,Nat.card_Icc]
    exact_mod_cast (show n/2 + 1 - 1 ≤ 63 by omega)
  unfold Near at *
  rw [total_layers,Int.cast_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs he

end Near

end Erdos1045.Cone.Plain.PSD
