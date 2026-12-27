module

public import Diameter.Defs
public import Diameter.OddBridgeDefs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exact trigonometric sums on the half grid

The even midpoint has weight one half. This convention makes the same
tail formula valid for both parities.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection.Bridge

open Real Finset Perimeter OddCase

variable {n l k : ℕ}

def dir (n k l : ℕ) : ℝ :=
  sin ((2 * k + 1 : ℝ) * angle n l) / sin (angle n l)

def cs (n l j : ℕ) : ℝ := cos (2 * angle n (j*l))
def ss (n l j : ℕ) : ℝ := sin (angle n (j*l))^2

theorem layers_eq (n : ℕ) : layers n = Ioc 0 (n/2) := by
  ext j
  rw [mem_layers, mem_Ioc]

theorem angle_mul (n j l : ℕ) : angle n (j*l) = j * angle n l := by
  unfold angle
  push_cast
  ring

theorem cs_ss (n l j : ℕ) : cs n l j = 1 - 2 * ss n l j := by
  exact Real.cos_two_mul_eq_one_sub _

theorem sum_cs (k : ℕ) (hs : sin (angle n l) ≠ 0) :
    ∑ j ∈ Ioc 0 k, cs n l j = (dir n k l - 1) / 2 := by
  induction k with
  | zero => simp [dir, div_self hs]
  | succ k ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le k), ih, cs, angle_mul]
    unfold dir
    push_cast
    have he (x : ℝ) :
        sin ((2 * ((k:ℝ) + 1) + 1)*x) - sin ((2 * k + 1 : ℝ)*x) =
          2 * cos (2 * (((k:ℝ)+1)*x)) * sin x := by
      rw [show (2*((k:ℝ)+1)+1)*x = 2*(((k:ℝ)+1)*x)+x by ring,
        show (2*k+1:ℝ)*x = 2*(((k:ℝ)+1)*x)-x by ring, sin_add, sin_sub]
      ring
    field_simp
    have ha := he (angle n l)
    ring_nf at ha ⊢
    linarith only [ha]

theorem sum_ss (k : ℕ) (hs : sin (angle n l) ≠ 0) :
    ∑ j ∈ Ioc 0 k, ss n l j = (2 * k + 1 - dir n k l) / 4 := by
  have h := sum_cs k hs
  simp only [cs_ss, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Ioc,
    Nat.sub_zero, mul_one] at h
  linarith only [h]

theorem sum_weighted (f : ℕ → ℝ) (hn : 2 ≤ n) :
    ∑ j ∈ layers n, weight n j * f j =
    (∑ j ∈ Ioc 0 (n/2), f j) - (if 2*(n/2) = n then f (n/2)/2 else 0) := by
  rw [layers_eq]
  by_cases he : 2*(n/2) = n
  · have h (j : ℕ) : weight n j * f j = f j - (if n/2 = j then f j / 2 else 0) := by
      unfold weight
      split_ifs <;> first | omega | ring
    simp_rw [h, sum_sub_distrib]
    rw [sum_ite_eq_of_mem _ _ _ (show n/2 ∈ Ioc 0 (n/2) by rw [mem_Ioc]; omega),
      ite_eq_left he]
  · have h (j : ℕ) : weight n j = 1 := by
      rw [weight, ite_eq_right (by omega)]
    simp [h, he]

theorem sum_weights (hn : 2 ≤ n) : ∑ j ∈ layers n, weight n j = ((n:ℝ)-1)/2 := by
  have h := sum_weighted (fun _ => 1) hn
  simp only [mul_one, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero] at h
  rw [h]
  split
  · rename_i he
    have he' : (2:ℝ) * ((n/2 : ℕ):ℝ) = n := by exact_mod_cast he
    linarith
  · have he' : (2:ℝ) * ((n/2 : ℕ):ℝ) + 1 = n := by
      exact_mod_cast (show 2*(n/2)+1=n by omega)
    linarith

variable [NeZero n]

theorem end_dir (hs : sin (angle n l) ≠ 0) :
    dir n (n/2) l = if 2*(n/2) = n then cs n l (n/2) else 0 := by
  have hn : (n:ℝ) ≠ 0 := NeZero.ne _
  have h : n * angle n l = (l:ℝ) * π := by unfold angle; field_simp
  unfold dir
  split
  · rename_i he
    have he' : (2:ℝ) * ((n/2 : ℕ):ℝ) = n := by exact_mod_cast he
    rw [cs, angle_mul, ← mul_assoc, he', add_mul, one_mul, h, sin_add, sin_nat_mul_pi,
      zero_mul, zero_add, mul_div_cancel_right₀ _ hs]
  · have he' : (2:ℝ) * ((n/2 : ℕ):ℝ) + 1 = n := by
      exact_mod_cast (show 2*(n/2)+1=n by omega)
    rw [he', h, sin_nat_mul_pi, zero_div]

theorem full_cs (hl : 0 < l) (hl' : l ≤ n/2) :
    ∑ j ∈ layers n, weight n j * cs n l j = -1/2 := by
  have hs := (sin_angle_pos hl hl').ne'
  rw [sum_weighted _ (by omega), sum_cs _ hs, end_dir hs]
  split <;> ring

theorem full_ss (hl : 0 < l) (hl' : l ≤ n/2) :
    ∑ j ∈ layers n, weight n j * ss n l j = (n:ℝ) / 4 := by
  have h := full_cs hl hl'
  simp only [cs_ss, mul_sub, mul_one, sum_sub_distrib, sum_weights (by omega : 2 ≤ n)] at h
  have hh : ∑ j ∈ layers n, weight n j * (2 * ss n l j) =
      2 * ∑ j ∈ layers n, weight n j * ss n l j := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  linarith only [h, hh]

omit [NeZero n] in
theorem decompose (f : ℕ → ℝ) (hk : 2*k < n) :
    ∑ j ∈ layers n, weight n j * f j =
    (∑ j ∈ Ioc 0 k, f j) + ∑ j ∈ Ioc k (n/2), weight n j * f j := by
  rw [layers_eq, ← sum_Ioc_consecutive _ (Nat.zero_le k) (by omega : k ≤ n/2)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [weight, ite_eq_right (by have := (mem_Ioc.mp hj).2; omega), one_mul]

theorem tail_cs (hl : 0 < l) (hl' : l ≤ n/2) (hk : 2*k < n) :
    ∑ j ∈ Ioc k (n/2), weight n j * cs n l j = -dir n k l / 2 := by
  have h := full_cs hl hl'
  rw [decompose _ hk, sum_cs _ (sin_angle_pos hl hl').ne'] at h
  linarith

omit [NeZero n] in
theorem tail_count (hn : 2 ≤ n) (hk : 2*k < n) :
    ∑ j ∈ Ioc k (n/2), weight n j = ((n:ℝ)-1)/2 - k := by
  have h := decompose (fun _ => 1) hk
  simp only [mul_one, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, sum_weights hn] at h
  linarith

end Erdos1045.Projection.Bridge
