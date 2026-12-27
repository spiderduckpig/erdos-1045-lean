module

public import Diameter.BasePenalty
public import Diameter.AlgebraPiecewise
public import Mathlib.Data.Fintype.Powerset

/-!
# Polynomial majorants and a common algebraic choice

At a trial point retain all nonnegative constraint residuals, including zeros.
The omitted residuals remain negative nearby. Squaring the retained residuals
gives a local upper bound touching the original loss, so a local minimum
persists for the polynomial. This also handles several simultaneous contacts.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Penalty

open MvPolynomial Finset Filter Topology

variable {n : ℕ}

theorem card_index (n : ℕ) : Fintype.card (Index n) = 2 * n + 1 := by
  simp [Index, Nat.mul_comm]

theorem admissible_closed (A : Finset (Edge n)) : IsClosed {x | admissible A x} := by
  change IsClosed ({_x : Index n → ℝ | A ⊆ pairs n} ∩
    {x | ∀ e ∈ A, 0 ≤ aeval x (residual e)})
  refine isClosed_const.inter ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (Elimination.continuous_value _)

def active (x : Index n → ℝ) : Finset (Edge n) :=
  (pairs n).filter fun e => 0 ≤ aeval x (residual e)

theorem admissible_active (x : Index n → ℝ) : admissible (active x) x :=
  ⟨filter_subset _ _, fun _ h => (mem_filter.mp h).2⟩

theorem eventually_inactive (x : Index n → ℝ) :
    ∀ᶠ y in 𝓝 x, ∀ e ∈ pairs n, e ∉ active x → aeval y (residual e) ≤ 0 := by
  refine (eventually_all_finset _).mpr fun e he => ?_
  by_cases h : e ∈ active x
  · exact Eventually.of_forall fun _ hn => (hn h).elim
  have hlt : aeval x (residual e) < 0 :=
    lt_of_not_ge fun hn => h (mem_filter.mpr ⟨he, hn⟩)
  have ht : Tendsto (fun y => aeval y (residual e)) (𝓝 x) (𝓝 (aeval x (residual e))) :=
    (Elimination.continuous_value _).continuousAt
  exact (ht.eventually (eventually_lt_nhds hlt)).mono fun _ hy _ => hy.le

theorem loss_restrict {A : Finset (Edge n)} (hA : A ⊆ pairs n)
    {y : Index n → ℝ} (hy : ∀ e ∈ pairs n, e ∉ A → aeval y (residual e) ≤ 0) :
    loss y = aeval y (fixedPart n) + ∑ e ∈ A, max (aeval y (residual e)) 0 ^ 2 := by
  unfold loss
  refine congrArg (_ + ·) (sum_subset hA ?_).symm
  intro e he hne
  rw [max_eq_right (hy e he hne)]
  norm_num

theorem local_majorant (x : Index n → ℝ) :
    ∃ A, admissible A x ∧ loss x = aeval x (piece A) ∧
      ∀ᶠ y in 𝓝 x, loss y ≤ aeval y (piece A) := by
  have had := admissible_active x
  have hstay := eventually_inactive x
  refine ⟨active x, had, ?_, ?_⟩
  · rw [loss_restrict had.1 hstay.self_of_nhds, piece, map_add, map_sum]
    refine congrArg (_ + ·) (sum_congr rfl fun e he => ?_)
    rw [max_eq_left (had.2 e he), map_pow]
  · filter_upwards [hstay] with y hy
    rw [loss_restrict had.1 hy, piece, map_add, map_sum]
    refine add_le_add le_rfl (sum_le_sum fun e _ => ?_)
    rw [map_pow]
    rcases le_total (aeval y (residual e)) 0 with h | h
    · rw [max_eq_right h]
      simpa using sq_nonneg (aeval y (residual e))
    · rw [max_eq_left h]

/-- The degree bound for each partial derivative. -/
def D (n : ℕ) : ℕ := max 3 (2 * (n * (n - 1)) - 1)

theorem squared_degree (e : Edge n) : (squared e).totalDegree ≤ 2 := by
  have h (b : Bool) : ((coord e.1 b - coord e.2 b) ^ 2).totalDegree ≤ 2 := by
    refine (totalDegree_pow _ _).trans ?_
    apply (Nat.mul_le_mul_left 2 (totalDegree_sub _ _)).trans
    simp [coord]
  exact (totalDegree_add _ _).trans (max_le (h false) (h true))

theorem product_degree (n : ℕ) : (product n).totalDegree ≤ n * (n - 1) := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ pairs n, 2 := sum_le_sum fun e _ => squared_degree e
    _ ≤ n * (n - 1) := by
      rw [sum_const, smul_eq_mul, card_pairs, Nat.choose_two_right]
      omega

theorem pin_degree (n : ℕ) : (pin n).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_add _ _).trans (by simp [coord])

theorem piece_degree (A : Finset (Edge n)) : (piece A).totalDegree ≤ D n + 1 := by
  have hD : 4 ≤ D n + 1 := by unfold D; omega
  have hp : (fixedPart n).totalDegree ≤ D n + 1 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ((pin_degree n).trans (by omega)))
    refine (totalDegree_pow _ _).trans ?_
    apply (Nat.mul_le_mul_left 2 (totalDegree_sub _ _)).trans
    rw [totalDegree_X]
    unfold D
    have := product_degree n
    omega
  refine (totalDegree_add _ _).trans (max_le hp (totalDegree_finsetSum_le ?_))
  intro e _
  refine (totalDegree_pow _ _).trans ?_
  have hr : (residual e).totalDegree ≤ 2 :=
    (totalDegree_sub_C_le _ _).trans (squared_degree e)
  omega

/-- A single optimizer and a single set of contact pairs work simultaneously
for all polynomial observables in the 2n+1 real coordinates. -/
theorem exists_recovery (n : ℕ) :
    ∃ (x : Index n → ℝ) (A : Finset (Edge n)), loss x = 0 ∧ x none = M n ∧ admissible A x ∧
      ∀ p : Poly n, Polynomial.aeval (aeval x p)
        (Elimination.fixedPoly (piece A) none (D n) p) = 0 := by
  obtain ⟨u, hu, hmax⟩ := exists_zero_at_M n
  rw [← hmax]
  apply Elimination.piecewise_recovery loss piece admissible none (D n)
    (continuous_loss n) loss_nonneg admissible_closed local_majorant piece_degree
    (Metric.closedBall (0 : Index n → ℝ) (M n + 3)) (isCompact_closedBall _ _)
    zero_interior u hu
  intro y hy
  exact (value_le_M hy).trans_eq hmax.symm

theorem optimal_of_recovery {x : Index n → ℝ} (hx : loss x = 0) (hv : x none = M n) :
    Optimal (points x) :=
  ⟨((loss_zero_iff x).mp hx).2.2, ((loss_zero_iff x).mp hx).1.symm.trans hv⟩

theorem fixed_degree (A : Finset (Edge n)) (p : Poly n) :
    (Elimination.fixedPoly (piece A) none (D n) p).natDegree ≤ D n ^ (2 * n + 1) := by
  rw [← card_index]
  exact Elimination.fixedPoly_degree _ _ _ _

theorem exists_value_polynomial (n : ℕ) :
    ∃ p : Polynomial ℚ, p ≠ 0 ∧ Polynomial.aeval (M n) p = 0 ∧
      p.natDegree ≤ D n ^ (2 * n + 1) := by
  obtain ⟨x, A, _, hv, _, hall⟩ := exists_recovery n
  refine ⟨_, Elimination.fixedPoly_ne_zero (piece A) none (D n) (X none), ?_,
    fixed_degree A (X none)⟩
  simpa only [aeval_X, hv] using hall (X none)

end Erdos1045.Penalty
