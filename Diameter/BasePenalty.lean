module

public import Diameter.AlgebraLimit
public import Diameter.BaseGridCore
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A penalty in two coordinates per site

The value coordinate is the product of squared distances over unordered pairs.
Pinning the first point removes translations. Each inequality is enforced by
the square of the positive part of its residual, without any slack variables.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Penalty

open MvPolynomial Finset Filter Topology

abbrev Index (n : ℕ) := Option (Fin n × Bool)
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Poly (n : ℕ) := MvPolynomial (Index n) ℚ

variable {n : ℕ}

def pairs (n : ℕ) : Finset (Edge n) :=
  (univ ×ˢ univ).filter fun e : Edge n => e.1 < e.2

@[simp] theorem mem_pairs {e : Edge n} : e ∈ pairs n ↔ e.1 < e.2 := by
  simp [pairs]

theorem card_pairs (n : ℕ) : (pairs n).card = n.choose 2 := by
  rw [pairs, card_product_filter_lt, card_univ, Fintype.card_fin]

def points (x : Index n → ℝ) (i : Fin n) : ℂ :=
  ⟨x (some (i, false)), x (some (i, true))⟩

def coord (i : Fin n) (b : Bool) : Poly n := X (some (i, b))

def squared (e : Edge n) : Poly n :=
  (coord e.1 false - coord e.2 false) ^ 2 + (coord e.1 true - coord e.2 true) ^ 2

def product (n : ℕ) : Poly n := ∏ e ∈ pairs n, squared e

def residual (e : Edge n) : Poly n := squared e - C 4

def anchors (n : ℕ) : Finset (Fin n) := univ.filter fun i => i.val = 0

def pin (n : ℕ) : Poly n :=
  ∑ i ∈ anchors n, (coord i false ^ 2 + coord i true ^ 2)

def fixedPart (n : ℕ) : Poly n := (X none - product n) ^ 2 + pin n

def loss (x : Index n → ℝ) : ℝ :=
  aeval x (fixedPart n) + ∑ e ∈ pairs n, max (aeval x (residual e)) 0 ^ 2

def piece (A : Finset (Edge n)) : Poly n := fixedPart n + ∑ e ∈ A, residual e ^ 2

def admissible (A : Finset (Edge n)) (x : Index n → ℝ) : Prop :=
  A ⊆ pairs n ∧ ∀ e ∈ A, 0 ≤ aeval x (residual e)

theorem squared_eval (x : Index n → ℝ) (e : Edge n) :
    aeval x (squared e) = ‖points x e.1 - points x e.2‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [squared, coord, points, sq]

theorem product_eval (x : Index n → ℝ) :
    aeval x (product n) = Δ (points x) := by
  rw [product, map_prod, pairs, prod_filter, prod_product, Δ_eq_prod_sq]
  simp only [squared_eval]

theorem residual_eval (x : Index n → ℝ) (e : Edge n) :
    aeval x (residual e) = ‖points x e.1 - points x e.2‖ ^ 2 - 4 := by
  simp [residual, squared_eval]

theorem pin_eval (x : Index n → ℝ) :
    aeval x (pin n) = ∑ i ∈ anchors n, ‖points x i‖ ^ 2 := by
  simp only [pin, map_sum, Complex.sq_norm, Complex.normSq_apply]
  simp [coord, points, sq]

theorem loss_eval (x : Index n → ℝ) :
    loss x = (x none - Δ (points x)) ^ 2 + (∑ i ∈ anchors n, ‖points x i‖ ^ 2) +
      ∑ e ∈ pairs n, max (aeval x (residual e)) 0 ^ 2 := by
  simp only [loss, fixedPart, map_add, map_pow, map_sub, aeval_X, product_eval, pin_eval]

theorem loss_nonneg (x : Index n → ℝ) : 0 ≤ loss x := by
  rw [loss_eval]
  exact add_nonneg (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem continuous_loss (n : ℕ) : Continuous (loss (n := n)) := by
  unfold loss
  exact (Elimination.continuous_value _).add (continuous_finsetSum _ fun _ _ =>
    ((Elimination.continuous_value _).max continuous_const).pow 2)

theorem feasible_iff (x : Index n → ℝ) :
    Feasible (points x) ↔ ∀ e ∈ pairs n, max (aeval x (residual e)) 0 = 0 := by
  have he (e : Edge n) :
      max (aeval x (residual e)) 0 = 0 ↔ ‖points x e.1 - points x e.2‖ ≤ 2 := by
    rw [max_eq_right_iff, residual_eval, sub_nonpos,
      ← sq_le_sq₀ (norm_nonneg _) zero_le_two]
    norm_num
  constructor
  · intro hf e _
    exact (he e).mpr (hf _ _)
  · intro h i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact (he (i, j)).mp (h _ (mem_pairs.mpr hij))
    · simp
    · rw [norm_sub_rev]
      exact (he (j, i)).mp (h _ (mem_pairs.mpr hij))

theorem loss_zero_iff (x : Index n → ℝ) :
    loss x = 0 ↔ x none = Δ (points x) ∧
      (∀ i : Fin n, i.val = 0 → points x i = 0) ∧ Feasible (points x) := by
  rw [loss_eval, add_eq_zero_iff_of_nonneg
      (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _),
    sum_sq_eq_zero_iff, sum_sq_eq_zero_iff, feasible_iff]
  simp [anchors, sub_eq_zero, and_assoc]

theorem value_le_M {x : Index n → ℝ} (hx : loss x = 0) : x none ≤ M n := by
  obtain ⟨he, _, hf⟩ := (loss_zero_iff x).mp hx
  exact he.trans_le (Δ_le_M hf)

theorem norm_points_le {x : Index n → ℝ} (hx : loss x = 0) (i : Fin n) :
    ‖points x i‖ ≤ 2 := by
  obtain ⟨_, hp, hf⟩ := (loss_zero_iff x).mp hx
  let a : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  simpa only [hp a rfl, sub_zero] using hf i a

theorem zero_interior (x : Index n → ℝ) (hx : loss x = 0) :
    Metric.closedBall (0 : Index n → ℝ) (M n + 3) ∈ 𝓝 x := by
  have hlt : (2 : ℝ) < M n + 3 := by linarith [M_pos n]
  apply Metric.closedBall_mem_nhds_of_mem
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by linarith)]
  intro j
  rw [Real.norm_eq_abs]
  rcases j with _ | ⟨i, b⟩
  · have hx0 : 0 ≤ x none := (Δ_nonneg _).trans_eq ((loss_zero_iff x).mp hx).1.symm
    rw [abs_of_nonneg hx0]
    linarith [value_le_M hx]
  · cases b
    · exact ((Complex.abs_re_le_norm (points x i)).trans (norm_points_le hx i)).trans_lt hlt
    · exact ((Complex.abs_im_le_norm (points x i)).trans (norm_points_le hx i)).trans_lt hlt

def encode (z : Fin n → ℂ) : Index n → ℝ
  | none => Δ z
  | some (i, false) => (z i).re
  | some (i, true) => (z i).im

theorem points_encode (z : Fin n → ℂ) : points (encode z) = z := by
  funext i
  rfl

theorem exists_zero_at_M (n : ℕ) : ∃ u : Index n → ℝ, loss u = 0 ∧ u none = M n := by
  have hn : ∃ z : Fin n → ℂ, Optimal z ∧ ∀ i : Fin n, i.val = 0 → z i = 0 := by
    cases n with
    | zero =>
      obtain ⟨z, hz⟩ := exists_optimal 0
      exact ⟨z, hz, fun i => Fin.elim0 i⟩
    | succ m =>
      obtain ⟨z, hz, h0, _⟩ := exists_optimal_at_zero (0 : Fin (m + 1))
      exact ⟨z, hz, fun i hi => (congrArg z (Fin.ext hi : i = 0)).trans h0⟩
  obtain ⟨z, hz, hp⟩ := hn
  refine ⟨encode z, (loss_zero_iff _).mpr ?_, hz.2⟩
  rw [points_encode]
  exact ⟨rfl, hp, hz.1⟩

end Erdos1045.Penalty
