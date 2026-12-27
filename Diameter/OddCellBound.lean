module

public import Diameter.Defs
public import Diameter.OddCellAverage

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green.Cell

open Real Finset intervalIntegral

variable {n : ℕ} [NeZero n] {A : ℝ} {f : Fin n → ℝ}

/-- Pointwise bounds on each cell hold after integration and summation. -/
theorem majorize {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hu : ∀ (i : Fin n) (t : ℝ), f i * g t ≤ A * h t) :
    weighted f g ≤ A * ∫ t in left n 0..left n 0+2*π, h t := by
  rw [← left_end n, ← sum_integral_adjacent_intervals (a := left n) (n := n)
    (fun k _ => hh.intervalIntegrable _ _),
    ← Fin.sum_univ_eq_sum_range (fun i => ∫ t in left n i..left n (i+1), h t),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact integral_mono_on (left_le n i.val)
    ((continuous_const.mul hg).intervalIntegrable _ _)
    ((continuous_const.mul hh).intervalIntegrable _ _) (fun t _ => hu i t)

omit [NeZero n] in
theorem sign_mul_le (hf : IsSign A f) (ha : 0 ≤ A) (i : Fin n) (x : ℝ) :
    f i * x ≤ A * |x| := by
  have habs : |f i| = A := by
    rcases hf i with h | h <;> rw [h] <;> simp [abs_of_nonneg ha]
  exact (le_abs_self _).trans_eq (by rw [abs_mul, habs])

theorem third_bound (hf : IsSign A f) (ha : 0 ≤ A) (p : ℝ) :
    response f 3 p ≤ A * 4 := by
  have h := majorize (g := fun t => cos (3*t+p)) (h := fun t => |cos (3*t+p)|)
    (f := f) (A := A) (by fun_prop) (by fun_prop)
    (fun i t => sign_mul_le hf ha i _)
  rw [third_integral] at h
  simpa only [response, Nat.cast_ofNat] using h

omit [NeZero n] in
theorem weighted_add {g h : ℝ → ℝ} (f : Fin n → ℝ) (hg : Continuous g) (hh : Continuous h) :
    weighted f (fun t => g t + h t) = weighted f g + weighted f h := by
  unfold weighted
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hh.intervalIntegrable _ _),
      mul_add]

omit [NeZero n] in
theorem weighted_mul (f : Fin n → ℝ) (r : ℝ) (g : ℝ → ℝ) :
    weighted f (fun t => r * g t) = r * weighted f g := by
  unfold weighted
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [intervalIntegral.integral_const_mul]; ring

theorem third_cross_bound (hf : IsSign A f) (ha : 0 ≤ A) (p q : ℝ)
    {k : ℕ} (hk : k = 2 ∨ k = 4) :
    response f 3 p + weighted f (fun t => cos (3*t+p) * cos ((k:ℝ)*t+q)) ≤ A * 4 := by
  let g (t : ℝ) := cos (3*t+p)
  let v (t : ℝ) := cos ((k:ℝ)*t+q)
  have hg : Continuous g := by unfold g; fun_prop
  have hv : Continuous v := by unfold v; fun_prop
  have h' := majorize (f := f) (A := A)
    (g := fun t => g t + g t * v t) (h := fun t => |g t| + |g t| * v t)
    (by fun_prop) (by fun_prop) (fun i t => by
      have hp : 0 ≤ 1 + v t := by unfold v; linarith only [neg_one_le_cos ((k:ℝ)*t+q)]
      linarith only [mul_le_mul_of_nonneg_right (sign_mul_le hf ha i (g t)) hp])
  have hgv : Continuous (fun t => g t * v t) := by fun_prop
  have hav : Continuous (fun t => |g t| * v t) := by fun_prop
  have hag : Continuous (fun t => |g t|) := hg.abs
  rw [weighted_add f hg hgv, intervalIntegral.integral_add (hag.intervalIntegrable _ _)
    (hav.intervalIntegrable _ _)] at h'
  unfold g v at h'
  rw [third_integral, third_cross _ _ _ hk, add_zero] at h'
  simpa only [response, Nat.cast_ofNat] using h'

end Erdos1045.Box.Green.Cell
