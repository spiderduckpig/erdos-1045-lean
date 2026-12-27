module

public import Diameter.AlgebraLimit
public import Diameter.Base
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# A rational polynomial for the maximum distance product

Each squared distance has a slack variable for the bound four. Including
distances to the origin restricts the configuration to a fixed compact disk,
which suffices by translation. The distinguished variable is a signed square
root of the product of the squared ordered distances.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

namespace DiameterSystem

open MvPolynomial Finset Topology

/-- The index `none` is the value. At each site we use two coordinates and
one slack per distance constraint, including a distance to the origin. -/
abbrev Index (n : ℕ) := Option (Fin n × (Bool ⊕ Option (Fin n)))

variable {n : ℕ}

def coord (i : Fin n) (b : Bool) : MvPolynomial (Index n) ℚ :=
  X (some (i, .inl b))

def slack (i : Fin n) (j : Option (Fin n)) : Index n := some (i, .inr j)

def points (x : Index n → ℝ) (i : Fin n) : ℂ :=
  ⟨x (some (i, .inl false)), x (some (i, .inl true))⟩

def diff (z : Fin n → ℂ) (i : Fin n) (j : Option (Fin n)) : ℂ :=
  z i - j.elim 0 z

def squared (i : Fin n) (j : Option (Fin n)) : MvPolynomial (Index n) ℚ :=
  (coord i false - j.elim 0 (fun k => coord k false)) ^ 2 +
  (coord i true - j.elim 0 (fun k => coord k true)) ^ 2

lemma squared_eval (x : Index n → ℝ) (i : Fin n) (j : Option (Fin n)) :
    aeval x (squared i j) = ‖diff (points x) i j‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  cases j <;> simp [squared, coord, diff, points, sq]

def productSq (n : ℕ) : MvPolynomial (Index n) ℚ :=
  ∏ i : Fin n, ∏ j ∈ univ.erase i, squared i (some j)

lemma productSq_eval (x : Index n → ℝ) :
    aeval x (productSq n) = Δ (points x) ^ 2 := by
  simp only [productSq, map_prod, squared_eval, prod_pow]
  rfl

/-- The sum of squares of all diameter, disk and value residuals. -/
def penalty (n : ℕ) : MvPolynomial (Index n) ℚ :=
  (X none ^ 2 - productSq n) ^ 2 +
    ∑ p : Fin n × Option (Fin n), (squared p.1 p.2 + X (slack p.1 p.2) ^ 2 - 4) ^ 2

lemma penalty_eval (x : Index n → ℝ) :
    aeval x (penalty n) =
      (x none ^ 2 - Δ (points x) ^ 2) ^ 2 +
      ∑ p : Fin n × Option (Fin n),
        (‖diff (points x) p.1 p.2‖ ^ 2 + x (slack p.1 p.2) ^ 2 - 4) ^ 2 := by
  simp only [penalty, map_add, map_sub, map_pow, aeval_X, productSq_eval, map_sum,
    squared_eval, aeval_ofNat]

lemma penalty_nonneg (x : Index n → ℝ) : 0 ≤ aeval x (penalty n) := by
  rw [penalty_eval]
  exact add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

lemma penalty_zero_iff (x : Index n → ℝ) :
    aeval x (penalty n) = 0 ↔
      |x none| = Δ (points x) ∧
      ∀ i j, ‖diff (points x) i j‖ ^ 2 + x (slack i j) ^ 2 = 4 := by
  rw [penalty_eval, add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _), sum_sq_eq_zero_iff]
  simp [sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg (Δ_nonneg _), sub_eq_zero, Prod.forall]

lemma slack_bounds {a b : ℝ} (h : a ^ 2 + b ^ 2 = 4) :
    a ≤ 2 ∧ |b| ≤ 2 := by
  constructor
  · nlinarith [sq_nonneg b]
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg a]

lemma feasible_of_zero {x : Index n → ℝ} (hx : aeval x (penalty n) = 0) :
    Feasible (points x) :=
  fun i j => (slack_bounds (((penalty_zero_iff x).mp hx).2 i (some j))).1

lemma abs_value_le_M {x : Index n → ℝ} (hx : aeval x (penalty n) = 0) :
    |x none| ≤ M n :=
  ((penalty_zero_iff x).mp hx).1.trans_le (Δ_le_M (feasible_of_zero hx))

lemma zero_interior (x : Index n → ℝ) (hx : aeval x (penalty n) = 0) :
    Metric.closedBall (0 : Index n → ℝ) (M n + 3) ∈ 𝓝 x := by
  have hm := M_pos n
  have hlt : (2 : ℝ) < M n + 3 := by linarith
  have h := ((penalty_zero_iff x).mp hx).2
  have hp (i : Fin n) : ‖points x i‖ ≤ 2 := by
    simpa [diff] using (slack_bounds (h i none)).1
  apply Metric.closedBall_mem_nhds_of_mem
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by linarith)]
  intro k
  rw [Real.norm_eq_abs]
  rcases k with _ | ⟨i, b | j⟩
  · exact lt_of_le_of_lt (abs_value_le_M hx) (by linarith)
  · cases b
    · exact ((Complex.abs_re_le_norm (points x i)).trans (hp i)).trans_lt hlt
    · exact ((Complex.abs_im_le_norm (points x i)).trans (hp i)).trans_lt hlt
  · exact (slack_bounds (h i j)).2.trans_lt hlt

/-- Lift normalized feasible points to the nonnegative value sheet. -/
def encode (z : Fin n → ℂ) : Index n → ℝ
  | none => Δ z
  | some (i, .inl false) => (z i).re
  | some (i, .inl true) => (z i).im
  | some (i, .inr j) => Real.sqrt (4 - ‖diff z i j‖ ^ 2)

lemma points_encode (z : Fin n → ℂ) : points (encode z) = z := by
  funext i
  rfl

lemma encode_zero {z : Fin n → ℂ} (hz : Feasible z) (hb : ∀ i, ‖z i‖ ≤ 2) :
    aeval (encode z) (penalty n) = 0 := by
  rw [penalty_zero_iff, points_encode]
  refine ⟨abs_of_nonneg (Δ_nonneg z), ?_⟩
  intro i j
  have hd : ‖diff z i j‖ ≤ 2 := by
    cases j with
    | none => simpa [diff] using hb i
    | some j => exact hz i j
  have h : 0 ≤ 4 - ‖diff z i j‖ ^ 2 := by nlinarith [norm_nonneg (diff z i j)]
  change ‖diff z i j‖ ^ 2 + Real.sqrt (4 - ‖diff z i j‖ ^ 2) ^ 2 = 4
  rw [Real.sq_sqrt h]
  ring

end DiameterSystem

/-- A rational polynomial given by a finite coefficient matrix from n. -/
def valuePoly (n : ℕ) : Polynomial ℚ :=
  Elimination.valuePolynomial (DiameterSystem.penalty n) none

theorem valuePoly_ne_zero (n : ℕ) : valuePoly n ≠ 0 :=
  Elimination.valuePolynomial_ne_zero _ _

open DiameterSystem in
theorem valuePoly_aeval (n : ℕ) :
    Polynomial.aeval (M n) (valuePoly n) = 0 := by
  obtain ⟨z, hz, hb⟩ := exists_optimal_normalized n
  have hv : encode z none = M n := hz.2
  rw [← hv]
  apply Elimination.valuePolynomial_zero (penalty n) none penalty_nonneg
    (Metric.closedBall (0 : Index n → ℝ) (M n + 3)) (isCompact_closedBall _ _)
    zero_interior (encode z) (encode_zero hz.1 hb)
  intro y hy
  rw [hv]
  exact (le_abs_self _).trans (abs_value_le_M hy)

theorem valuePoly_eval₂ (n : ℕ) :
    (valuePoly n).eval₂ (algebraMap ℚ ℝ) (M n) = 0 := by
  rw [← Polynomial.aeval_def]
  exact valuePoly_aeval n

theorem M_isAlgebraic (n : ℕ) : IsAlgebraic ℚ (M n) :=
  ⟨valuePoly n, valuePoly_ne_zero n, valuePoly_aeval n⟩

end Erdos1045
