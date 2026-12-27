module

public import Diameter.FiltersGrid
import Diameter.BuildAfterMatrixRoot62

@[expose] public section

namespace Erdos1045.Filters.Grid

open Finset Box

theorem product_error {a b x y : ℝ} (hx : |a - x| ≤ 1) (hy : |b - y| ≤ 1) :
    |a * b - x * y| ≤ |a| + |b| + 1 := by
  have h₁ : |a * (b - y)| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hy
  have h₂ : |b * (a - x)| ≤ |b| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  have h₃ : |(a - x) * (b - y)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx
  rw [show a * b - x * y = a * (b - y) + b * (a - x) - (a - x) * (b - y) by ring]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

/-- Integer accumulation with no rounding at intermediate stages. -/
def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => total f k + f k

theorem total_eq (f : ℕ → ℤ) (n : ℕ) :
    (total f n : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Int.cast_add, ih, sum_range_succ]

def dot (n d : ℕ) (t : Tables) : ℤ :=
  total (fun l => t.w l * t.c (l * d % n)) n

def radius (n d : ℕ) (t : Tables) : ℤ :=
  total (fun l => |t.w l| + |t.c (l * d % n)| + 1) n

theorem coefficient_sum (m scale d : ℕ) :
    (unit : ℝ)^2 * (scale * coefficient m d) =
    ∑ l ∈ range (2 * m),
      ((unit : ℝ) * weight (2 * m) scale l) *
      ((unit : ℝ) * Real.cos (Box.wave (2 * m) l d)) := by
  unfold coefficient Box.kernel
  rw [Finset.sum_range]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun l _ => ?_
  unfold weight
  ring

theorem dot_error {m scale : ℕ} {t : Tables}
    (hm : 0 < m) (ht : tablesCheck (2 * m) scale t = true) (d : ℕ) :
    |(dot (2 * m) d t : ℝ) - (unit : ℝ)^2 * (scale * coefficient m d)| ≤
    (radius (2 * m) d t : ℝ) := by
  rw [dot, radius, total_eq, total_eq, coefficient_sum, ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
  have hl' := mem_range.mp hl
  have hw := (tablesCheck_sound ht hl').1
  have hc := (tablesCheck_sound ht (Nat.mod_lt (l * d) (by omega))).2
  rw [cos_wave (by omega : 0 < 2 * m) l d]
  push_cast at hc ⊢
  exact product_error hw hc

def integer (p : Price) : ℤ :=
  if p.diff then p.amount else -(p.amount : ℤ)

theorem integer_eq (p : Price) : (integer p : ℝ) = p.signed := by
  simp [integer, Price.signed, apply_ite ((↑) : ℤ → ℝ)]

def priceCheck (m d : ℕ) (t : Tables) (p : List Price) : Bool :=
  decide (|(unit : ℤ) ^ 2 * integer (lookup p d) - dot (2 * m) d t| +
    radius (2 * m) d t ≤ (unit : ℤ) ^ 2)

theorem priceCheck_sound {m scale d : ℕ} {t : Tables} {p : List Price}
    (hm : 0 < m) (ht : tablesCheck (2 * m) scale t = true)
    (h : priceCheck m d t p = true) :
    |(lookup p d).signed - scale * coefficient m d| ≤ 1 := by
  have he : |(unit : ℝ)^2 * (integer (lookup p d) : ℝ) - dot (2 * m) d t| +
      (radius (2 * m) d t : ℝ) ≤ (unit : ℝ)^2 := by
    exact_mod_cast (of_decide_eq_true h)
  rw [integer_eq] at he
  have hu : 0 < (unit : ℝ)^2 := by unfold unit; positivity
  apply (mul_le_mul_iff_right₀ hu).mp
  rw [mul_one, ← abs_of_pos hu, ← abs_mul, mul_sub]
  rw [abs_of_pos hu]
  exact (abs_sub_le _ (dot (2 * m) d t : ℝ) _).trans
    ((add_le_add le_rfl (dot_error hm ht d)).trans he)

def pricesCheck (m : ℕ) (t : Tables) (p : List Price) : Bool :=
  (List.range (m - 1)).all fun j => priceCheck m (j + 1) t p

theorem pricesCheck_sound {m scale : ℕ} {t : Tables} {p : List Price}
    (hm : 0 < m) (ht : tablesCheck (2 * m) scale t = true)
    (h : pricesCheck m t p = true) : Accurate m scale p := by
  intro d hd hdm
  have hj := List.all_eq_true.mp h (d - 1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hd] at hj
  exact priceCheck_sound hm ht hj

end Erdos1045.Filters.Grid
