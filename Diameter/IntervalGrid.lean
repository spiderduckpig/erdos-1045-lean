module

public import Diameter.Defs
public import Diameter.Base
public import Diameter.IntervalSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Dist
public import Mathlib.Tactic.FieldSimp
import Diameter.BuildAfterSecantTicks72

@[expose] public section

namespace Erdos1045.GridTrial

open Finset

/-- Coordinates of consecutive vertices, packed into two natural numbers.
Shifting all coordinates by an integer leaves the test unchanged. -/
structure Grid where
  width : ℕ
  denom : ℕ
  xs : ℕ
  ys : ℕ

def digit (width data i : ℕ) : ℕ := (data >>> (i*width)) &&& (2^width - 1)

def Grid.x (g : Grid) (i : ℕ) := digit g.width g.xs i
def Grid.y (g : Grid) (i : ℕ) := digit g.width g.ys i

noncomputable def Grid.points (g : Grid) (n : ℕ) (i : Fin n) : ℂ :=
  ⟨(g.x i : ℝ) / g.denom, (g.y i : ℝ) / g.denom⟩

def Grid.distSq (g : Grid) (i j : ℕ) : ℕ :=
  Nat.dist (g.x i) (g.x j) ^ 2 + Nat.dist (g.y i) (g.y j) ^ 2

/-- A diameter violation zeros out the product. The diagonal contributes a factor of one
after normalization. -/
def Grid.factor (g : Grid) (i j : ℕ) : ℕ :=
  if i = j then g.denom ^ 2
  else if g.distSq i j ≤ 4 * g.denom ^ 2 then g.distSq i j else 0

def product (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => product f n * f n

/-- Truncate after each full row to bound the cost of the final multiplication. -/
def Grid.row (g : Grid) (s n i : ℕ) : ℕ :=
  (product (g.factor i) n * s) / ((g.denom ^ 2) ^ n * n ^ 2)

def Grid.total (g : Grid) (s n : ℕ) : ℕ := product (g.row s n) n

def Grid.lower (g : Grid) (s n : ℕ) : ℚ := (g.total s n : ℚ) / s ^ n

def Grid.Passes (g : Grid) (s n : ℕ) (q : ℚ) (k : ℕ) : Prop :=
  0 < g.denom ∧ 0 < s ∧ 0 < n ∧ (QI.point (2*q)).ExpOK k ∧
  ((QI.point (2*q)).exp k).hi < g.lower s n

instance (g : Grid) (s n : ℕ) (q : ℚ) (k : ℕ) : Decidable (g.Passes s n q k) := by
  unfold Grid.Passes
  infer_instance

theorem product_eq (f : ℕ → ℕ) (n : ℕ) : product f n = ∏ i : Fin n, f i := by
  rw [Fin.prod_univ_eq_prod_range]
  induction n with
  | zero => simp [product]
  | succ n ih => rw [product, prod_range_succ, ih]

theorem sq_dist_cast (u v : ℕ) : (Nat.dist u v : ℝ) ^ 2 = ((u : ℝ) - v) ^ 2 := by
  rcases le_total v u with h | h
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, sub_sq_comm]

namespace Grid

variable {g : Grid} {s n k : ℕ} {q : ℚ}

theorem norm_eq (g : Grid) (i j : Fin n) :
    ‖g.points n i - g.points n j‖ ^ 2 = (g.distSq i j : ℝ) / (g.denom : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, Complex.sub_re, Complex.sub_im]
  simp only [points, distSq, Nat.cast_add, Nat.cast_pow, sq_dist_cast, ← sub_div, div_pow, add_div]

theorem factor_pos (h : g.total s n ≠ 0) (i j : Fin n) : g.factor i j ≠ 0 := by
  rw [total, product_eq] at h
  have hr := prod_ne_zero_iff.mp h i (mem_univ _)
  intro hz
  have he : product (g.factor i) n = 0 := by
    rw [product_eq]
    exact prod_eq_zero (mem_univ j) hz
  exact hr (by simp [row, he])

theorem dist_le (h : g.total s n ≠ 0) (i j : Fin n) (hne : j ≠ i) :
    g.distSq i j ≤ 4 * g.denom ^ 2 := by
  have hne' : i.val ≠ j.val := fun he => hne (Fin.ext he.symm)
  by_contra hv
  exact factor_pos h i j (by simp [factor, hne', hv])

theorem feasible (hg : 0 < g.denom) (h : g.total s n ≠ 0) : Feasible (g.points n) := by
  intro i j
  by_cases hne : j = i
  · simp [hne]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [norm_eq, div_le_iff₀ (by positivity)]
  have he := dist_le h i j hne
  norm_num
  exact_mod_cast he

theorem product_div_eq (hg : 0 < g.denom) (h : g.total s n ≠ 0) (i : Fin n) :
    (product (g.factor i) n : ℝ) / ((g.denom : ℝ)^2)^n =
    (∏ j ∈ univ.erase i, ‖g.points n i - g.points n j‖) ^ 2 := by
  calc
    _ = ∏ j : Fin n, (g.factor i j : ℝ) / (g.denom : ℝ)^2 := by
      rw [product_eq, Nat.cast_prod, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    _ = _ := by
      have hdiag : (g.factor i i : ℝ) / (g.denom : ℝ)^2 = 1 := by
        simp only [factor, ite_true, Nat.cast_pow]
        exact div_self (by positivity)
      rw [← prod_erase_mul _ _ (mem_univ i), hdiag, mul_one, ← prod_pow]
      refine prod_congr rfl fun j hj => ?_
      have hne := (mem_erase.mp hj).1
      have he : i.val ≠ j.val := fun hv => hne (Fin.ext hv.symm)
      rw [norm_eq, factor, ite_eq_right he, ite_eq_left (dist_le h i j hne)]

theorem row_le (hg : 0 < g.denom) (hs : 0 < s) (hn : 0 < n)
    (h : g.total s n ≠ 0) (i : Fin n) :
    (g.row s n i : ℝ) / s ≤
    (∏ j ∈ univ.erase i, ‖g.points n i - g.points n j‖) ^ 2 / (n : ℝ) ^ 2 := by
  rw [← product_div_eq hg h, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  unfold row
  exact_mod_cast Nat.div_mul_le_self (product (g.factor i) n * s) ((g.denom ^ 2)^n * n^2)

theorem lower_le (hg : 0 < g.denom) (hs : 0 < s) (hn : 0 < n) (h : g.total s n ≠ 0) :
    (g.lower s n : ℝ) ≤ (Δ (g.points n) / (n : ℝ)^n)^2 := by
  calc
    _ = ∏ i : Fin n, (g.row s n i : ℝ) / s := by
      simp only [lower, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
      rw [total, product_eq, Nat.cast_prod, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin n, (∏ j ∈ univ.erase i, ‖g.points n i - g.points n j‖) ^ 2 / (n : ℝ) ^ 2 :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => row_le hg hs hn h i)
    _ = _ := by
      rw [prod_div_distrib, prod_pow, prod_const, card_univ, Fintype.card_fin, div_pow,
        ← pow_mul, Nat.mul_comm, pow_mul]
      rfl

theorem Passes.trial (h : g.Passes s n q k) :
    Feasible (g.points n) ∧ Real.exp (q : ℝ) < Δ (g.points n) / (n : ℝ)^n := by
  obtain ⟨hg, hs, hn, he, hh⟩ := h
  have hb := ((QI.holds_point (2*q)).exp k he).lt_of_hi_lt_lo (QI.holds_point (g.lower s n)) hh
  have ht : g.total s n ≠ 0 := by
    intro hz
    have hp := (Real.exp_pos _).trans hb
    simp [lower, hz] at hp
  refine ⟨feasible hg ht, ?_⟩
  rw [Rat.cast_mul, Rat.cast_ofNat, two_mul, Real.exp_add, ← sq] at hb
  have hl := hb.trans_le (lower_le hg hs hn ht)
  exact lt_of_not_ge fun hv => (not_le_of_gt hl)
    (pow_le_pow_left₀ (div_nonneg (Δ_nonneg _) (by positivity)) hv 2)

theorem Passes.exp_lt (h : g.Passes s n q k) :
    Real.exp (q : ℝ) < M n / (n : ℝ)^n :=
  h.trial.2.trans_le (div_le_div_of_nonneg_right (Δ_le_M h.trial.1) (by positivity))

theorem Passes.log_lt (h : g.Passes s n q k) :
    (q : ℝ) < Real.log (M n / (n : ℝ)^n) :=
  (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h.exp_lt)).mpr h.exp_lt

end Grid
end Erdos1045.GridTrial
