module

public import Diameter.StationaryTight
public import Diameter.IntervalGrid
import Diameter.BuildAfterBoxCriterion

/-! # Two-sided integer bounds for the value at a stationary root -/

@[expose] public section

noncomputable section

open Finset Metric

namespace Erdos1045.Stationary.Grid.Value

variable {n : ℕ} {Y : Input n} {x : State n}

def product (f : Fin n → ℕ) : ℕ :=
  GridTrial.product (fun i => if hi : i < n then f ⟨i,hi⟩ else 1) n

theorem product_eq (f : Fin n → ℕ) : product f = ∏ i, f i := by
  simp [product, GridTrial.product_eq]

def factor (Y : Input n) (upper : Bool) (i j : Fin n) : ℕ :=
  if i = j then 10^96 else
    (denom Y i j + if upper then 10^67 else -(10^67)).toNat

def scale : ℕ := 10^37

def row (Y : Input n) (upper : Bool) (i : Fin n) : ℕ :=
  (product (factor Y upper i) * scale) / ((10^96)^n * n^2) + if upper then 1 else 0

def bound (Y : Input n) (upper : Bool) : ℚ :=
  (product (row Y upper) : ℚ) / (scale : ℚ)^n

def pair (x : State n) (i j : Fin n) : ℝ :=
  if i = j then 1 else ‖points x i - points x j‖^2

theorem cast_toNat (a : ℤ) : (a.toNat : ℝ) = max (a:ℝ) 0 := by
  rw [← Int.cast_natCast, Int.toNat_eq_max, Int.cast_max, Int.cast_zero]

theorem factor_le (hx : x ∈ closedBall (decode Y) tightRadius)
    (hf : Feasible (points x)) (i j : Fin n) :
    (factor Y false i j : ℝ) / 10^96 ≤ pair x i j ∧
    pair x i j ≤ (factor Y true i j : ℝ) / 10^96 := by
  by_cases hij : i = j
  · norm_num [factor, pair, hij]
  have h := abs_le.mp (sq_tight hx hf i j)
  simp only [factor, pair, ite_eq_right hij, Bool.false_eq_true, ↓reduceIte, cast_toNat,
    Int.cast_add, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
  rw [div_le_iff₀ (by norm_num), le_div_iff₀ (by norm_num)]
  exact ⟨max_le (by linarith only [h.1]) (by positivity),
    le_max_of_le_left (by linarith only [h.2])⟩

theorem product_factor (Y : Input n) (upper : Bool) (i : Fin n) :
    (product (factor Y upper i) : ℝ) / ((10:ℝ)^96)^n =
      ∏ j, (factor Y upper i j : ℝ) / 10^96 := by
  rw [product_eq, Nat.cast_prod, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]

theorem row_bounds (hx : x ∈ closedBall (decode Y) tightRadius)
    (hf : Feasible (points x)) (hn : 0 < n) (i : Fin n) :
    (row Y false i : ℝ) / scale ≤ (∏ j, pair x i j) / (n : ℝ)^2 ∧
    (∏ j, pair x i j) / (n : ℝ)^2 ≤ (row Y true i : ℝ) / scale := by
  have hs : 0 < scale := by norm_num [scale]
  have hp (j : Fin n) : 0 ≤ pair x i j := by unfold pair; split <;> positivity
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right
      (prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => (factor_le hx hf i j).1))
      (by positivity))
    rw [← product_factor, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [row, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact_mod_cast Nat.div_mul_le_self (product (factor Y false i) * scale) ((10^96)^n * n^2)
  · refine le_trans (div_le_div_of_nonneg_right
      (prod_le_prod₀ (fun j _ => hp j) (fun j _ => (factor_le hx hf i j).2))
      (by positivity)) ?_
    rw [← product_factor, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [row, ↓reduceIte]
    rw [mul_comm _ (((10:ℝ)^96)^n * (n:ℝ)^2)]
    exact_mod_cast (Nat.lt_mul_div_succ (product (factor Y true i) * scale)
      (by positivity : 0 < (10^96)^n * n^2)).le

theorem bound_eq (Y : Input n) (upper : Bool) :
    (bound Y upper : ℝ) = ∏ i, (row Y upper i : ℝ) / scale := by
  simp only [bound, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
  rw [product_eq, Nat.cast_prod, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]

theorem pair_eq (x : State n) :
    (∏ i, (∏ j, pair x i j) / (n:ℝ)^2) = (Δ (points x) / (n:ℝ)^n)^2 := by
  have h (i : Fin n) : (∏ j, pair x i j) =
      (∏ j ∈ univ.erase i, ‖points x i - points x j‖)^2 := by
    rw [← prod_erase_mul _ _ (mem_univ i), show pair x i i = 1 by simp [pair], mul_one,
      ← prod_pow]
    exact prod_congr rfl (fun j hj => ite_eq_right (mem_erase.mp hj).1.symm)
  simp_rw [h]
  rw [prod_div_distrib, prod_pow, prod_const, card_univ, Fintype.card_fin, div_pow,
    ← pow_mul, Nat.mul_comm, pow_mul]
  rfl

theorem bounds (hx : x ∈ closedBall (decode Y) tightRadius)
    (hf : Feasible (points x)) (hn : 0 < n) :
    (bound Y false : ℝ) ≤ (Δ (points x) / (n:ℝ)^n)^2 ∧
    (Δ (points x) / (n:ℝ)^n)^2 ≤ (bound Y true : ℝ) := by
  rw [bound_eq, bound_eq, ← pair_eq]
  have hp (i j : Fin n) : 0 ≤ pair x i j := by unfold pair; split <;> positivity
  exact ⟨prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => (row_bounds hx hf hn i).1),
    prod_le_prod₀ (fun i _ => div_nonneg (prod_nonneg (fun j _ => hp i j)) (by positivity))
      (fun i _ => (row_bounds hx hf hn i).2)⟩

/-- A pair of exponential comparisons with the squared normalized product. -/
def Passes (Y : Input n) (l u : ℚ) (k : ℕ) : Prop :=
  0 < n ∧ (QI.point (2*l)).ExpOK k ∧ (QI.point (2*u)).ExpOK k ∧
  ((QI.point (2*l)).exp k).hi < bound Y false ∧
  bound Y true < ((QI.point (2*u)).exp k).lo

instance (Y : Input n) (l u : ℚ) (k : ℕ) : Decidable (Passes Y l u k) := by
  unfold Passes
  infer_instance

theorem Passes.log_bounds {l u : ℚ} {k : ℕ} (h : Passes Y l u k)
    (hx : x ∈ closedBall (decode Y) tightRadius) (hf : Feasible (points x)) :
    (l : ℝ) < Real.log (Δ (points x) / (n : ℝ)^n) ∧
    Real.log (Δ (points x) / (n : ℝ)^n) < (u : ℝ) := by
  obtain ⟨hn,hl,hu,cl,cu⟩ := h
  have hprod := bounds hx hf hn
  have a := (((QI.holds_point (2*l)).exp k hl).lt_of_hi_lt_lo
    (QI.holds_point (bound Y false)) cl).trans_le hprod.1
  have b := hprod.2.trans_lt ((QI.holds_point (bound Y true)).lt_of_hi_lt_lo
    ((QI.holds_point (2*u)).exp k hu) cu)
  rw [Rat.cast_mul, Rat.cast_ofNat, two_mul, Real.exp_add, ← sq] at a b
  have hp : Real.exp (l:ℝ) < Δ (points x) / (n:ℝ)^n := by
    exact lt_of_not_ge fun hv => (not_le_of_gt a)
      (pow_le_pow_left₀ (div_nonneg (Δ_nonneg _) (by positivity)) hv 2)
  have hpos := (Real.exp_pos _).trans hp
  refine ⟨(Real.lt_log_iff_exp_lt hpos).mpr hp, (Real.log_lt_iff_lt_exp hpos).mpr ?_⟩
  exact lt_of_not_ge fun hv => (not_le_of_gt b) (pow_le_pow_left₀ (Real.exp_pos _).le hv 2)

end Erdos1045.Stationary.Grid.Value
