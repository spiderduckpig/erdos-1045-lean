module

public import Diameter.AlgebraOpen
public import Diameter.BasePenaltyValue

/-!
# A single determinant for the diameter problem

A reciprocal variable excludes all diameter contacts at once. We take the
limit through strict competitors. The reciprocal may diverge, but the
projected ordinates remain bounded and a single branch recovers every
polynomial observable of the same optimum.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

open MvPolynomial Finset Filter Topology Penalty

namespace Barrier

open Elimination (forgetAux)

variable {n : ℕ}

/-- The product of all pairwise constraint residuals. -/
def boundary (n : ℕ) : Poly n := ∏ e ∈ pairs n, residual e

/-- One additional variable represents the reciprocal of the boundary product. -/
def energy (n : ℕ) : MvPolynomial (Option (Index n)) ℚ :=
  rename some (fixedPart n) +
    (X none * rename some (boundary n) - C 1) ^ 2

/-- A common degree for all partial derivatives of the energy. -/
def order (n : ℕ) : ℕ := 2 * (n * (n - 1)) + 1

lemma boundary_degree (n : ℕ) : (boundary n).totalDegree ≤ n * (n - 1) := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ pairs n, 2 := sum_le_sum fun e _ =>
      (totalDegree_sub_C_le _ _).trans (squared_degree e)
    _ ≤ n * (n - 1) := by
      rw [sum_const, smul_eq_mul, card_pairs, Nat.choose_two_right]
      omega

lemma energy_degree (n : ℕ) : (energy n).totalDegree ≤ order n + 1 := by
  unfold energy order
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    unfold fixedPart
    refine (totalDegree_add _ _).trans (max_le ?_ ((pin_degree _).trans (by omega)))
    refine (totalDegree_pow _ _).trans ?_
    apply (Nat.mul_le_mul_left 2 (totalDegree_sub _ _)).trans
    rw [totalDegree_X]
    have := product_degree n
    omega
  · refine (totalDegree_pow _ _).trans ?_
    apply (Nat.mul_le_mul_left 2 (totalDegree_sub_C_le _ _)).trans
    apply (Nat.mul_le_mul_left 2 (totalDegree_mul _ _)).trans
    rw [totalDegree_X]
    have := (totalDegree_rename_le some (boundary n)).trans (boundary_degree n)
    omega

lemma energy_eval (x : Option (Index n) → ℝ) :
    aeval x (energy n) = aeval (forgetAux x) (fixedPart n) +
      (x none * aeval (forgetAux x) (boundary n) - 1) ^ 2 := by
  simp [energy, aeval_rename, forgetAux]

lemma fixedPart_eval (y : Index n → ℝ) :
    aeval y (fixedPart n) = (y none - Δ (points y)) ^ 2 +
      ∑ i ∈ anchors n, ‖points y i‖ ^ 2 := by
  simp only [fixedPart, map_add, map_pow, map_sub, aeval_X, product_eval, pin_eval]

lemma energy_nonneg (x : Option (Index n) → ℝ) : 0 ≤ aeval x (energy n) := by
  rw [energy_eval, fixedPart_eval]
  exact add_nonneg (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
    (sq_nonneg _)

lemma loss_eq_fixedPart {y : Index n → ℝ} (hy : Feasible (points y)) :
    loss y = aeval y (fixedPart n) := by
  rw [loss, sum_eq_zero, add_zero]
  intro e he
  rw [(feasible_iff y).mp hy e he]
  norm_num

/-- Compactness is imposed on the projected variables alone. -/
def region (n : ℕ) : Set (Index n → ℝ) :=
  Metric.closedBall 0 (M n + 3) ∩ {y | Feasible (points y)}

lemma region_compact (n : ℕ) : IsCompact (region n) := by
  apply (isCompact_closedBall _ _).inter_right
  simp only [feasible_iff, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq ((Elimination.continuous_value _).max continuous_const) continuous_const

lemma region_zero (n : ℕ) : (0 : Index n → ℝ) ∈ region n := by
  constructor
  · rw [Metric.mem_closedBall, dist_self]
    linarith [M_pos n]
  · exact feasible_zero n

lemma loss_le_energy (x : Option (Index n) → ℝ) (hx : forgetAux x ∈ region n) :
    loss (forgetAux x) ≤ aeval x (energy n) := by
  rw [energy_eval, loss_eq_fixedPart hx.2]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma loss_lt_one_ball {y : Index n → ℝ} (hf : Feasible (points y)) (h : loss y < 1) :
    Metric.closedBall 0 (M n + 3) ∈ 𝓝 y := by
  rw [loss_eq_fixedPart hf, fixedPart_eval] at h
  have hsum : 0 ≤ ∑ i ∈ anchors n, ‖points y i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hp (i : Fin n) : ‖points y i‖ < 3 := by
    let a : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    have ha : a ∈ anchors n := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hs : ‖points y a‖ ^ 2 ≤ ∑ i ∈ anchors n, ‖points y i‖ ^ 2 :=
      single_le_sum (f := fun j => ‖points y j‖ ^ 2) (fun _ _ => sq_nonneg _) ha
    have hb : ‖points y a‖ < 1 := by nlinarith [sq_nonneg (y none - Δ (points y))]
    have he := (norm_sub_le (points y i - points y a) (-points y a))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at he
    linarith [hf i a]
  have hm := M_pos n
  have h3 : (3 : ℝ) < M n + 3 := by linarith
  apply Metric.closedBall_mem_nhds_of_mem
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by linarith)]
  intro i
  rw [Real.norm_eq_abs]
  rcases i with _ | ⟨i, b⟩
  · have hd : |y none - Δ (points y)| < 1 := by
      rw [← sq_lt_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
      linarith
    rw [abs_lt] at hd ⊢
    constructor <;> linarith [Δ_le_M hf, Δ_nonneg (points y)]
  · cases b
    · exact ((Complex.abs_re_le_norm (points y i)).trans_lt (hp i)).trans h3
    · exact ((Complex.abs_im_le_norm (points y i)).trans_lt (hp i)).trans h3

lemma region_interior (x : Option (Index n) → ℝ) (hx : forgetAux x ∈ region n)
    (h : aeval x (energy n) < 1) : region n ∈ 𝓝 (forgetAux x) := by
  let y := forgetAux x
  have hf : Feasible (points y) := hx.2
  have hb : aeval y (boundary n) ≠ 0 := by
    intro he
    rw [energy_eval, ← loss_eq_fixedPart hf, he] at h
    linarith [loss_nonneg y]
  rw [boundary, map_prod, prod_ne_zero_iff] at hb
  refine inter_mem (loss_lt_one_ball hf ((loss_le_energy x hx).trans_lt h)) ?_
  have hs : ∀ᶠ z in 𝓝 y, ∀ e ∈ pairs n, aeval z (residual e) < 0 := by
    refine (eventually_all_finset _).mpr fun e he => ?_
    have hle := max_eq_right_iff.mp ((feasible_iff y).mp hf e he)
    have ht := hle.lt_of_ne (hb e he)
    exact (Elimination.continuous_value _).continuousAt.eventually (eventually_lt_nhds ht)
  filter_upwards [hs] with z hz
  exact (feasible_iff z).mpr fun e he => max_eq_right (hz e he).le

/-- Shrinking an optimum gives strict competitors with arbitrarily close values. -/
lemma strict_competitor (n : ℕ) (b : ℝ) (hb : b < M n) :
    ∃ y : Index n → ℝ, loss y = 0 ∧ aeval y (boundary n) ≠ 0 ∧ b < y none := by
  obtain ⟨z, hz, hv⟩ := exists_zero_at_M n
  obtain ⟨hprod, hpin, hf⟩ := (loss_zero_iff z).mp hz
  let f := fun r : ℝ => r ^ (n * (n - 1)) * M n
  have hlim : Tendsto f (𝓝[<] 1) (𝓝 (M n)) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [f] using hc.continuousWithinAt (s := Set.Iio (1 : ℝ)) (x := 1) |>.tendsto
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr0, hr1, hrb⟩ := (hr.and
    ((show ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 from self_mem_nhdsWithin).and
      (hlim.eventually (eventually_gt_nhds hb)))).exists
  let w := fun i => (r : ℂ) * points z i
  have hrn : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg hr0.le
  have hdist (i j : Fin n) : ‖w i - w j‖ < 2 := by
    unfold w
    rw [← mul_sub, norm_mul, hrn]
    exact (mul_le_mul_of_nonneg_left (hf i j) hr0.le).trans_lt (by linarith)
  refine ⟨encode w, ?_, ?_, ?_⟩
  · rw [loss_zero_iff, points_encode]
    refine ⟨rfl, fun i hi => ?_, fun i j => (hdist i j).le⟩
    simp [w, hpin i hi]
  · rw [boundary, map_prod, prod_ne_zero_iff]
    intro e _
    rw [residual_eval, points_encode]
    exact ne_of_lt (by nlinarith [hdist e.1 e.2, norm_nonneg (w e.1 - w e.2)])
  · change b < Δ (fun i => (r : ℂ) * points z i)
    rw [Δ_mul, hrn, ← hprod, hv]
    exact hrb

/-- The zero locus in the extended space may omit the supremum itself. -/
lemma approach (n : ℕ) (b : ℝ) (hb : b < M n) :
    ∃ x : Option (Index n) → ℝ,
      forgetAux x ∈ region n ∧ aeval x (energy n) = 0 ∧ b < x (some none) := by
  obtain ⟨y, hy, hprod, hyb⟩ := strict_competitor n b hb
  let x : Option (Index n) → ℝ := fun j => j.elim (aeval y (boundary n))⁻¹ y
  have hxy : forgetAux x = y := rfl
  have hf := ((loss_zero_iff y).mp hy).2.2
  refine ⟨x, ⟨mem_of_mem_nhds (zero_interior y hy), hf⟩, ?_, hyb⟩
  rw [energy_eval, hxy, ← loss_eq_fixedPart hf, hy]
  change 0 + ((aeval y (boundary n))⁻¹ * aeval y (boundary n) - 1) ^ 2 = 0
  rw [inv_mul_cancel₀ hprod]
  norm_num

/-- One rational univariate polynomial per observable, with no enumeration
of contact sets. -/
def readout (p : Poly n) : Polynomial ℚ :=
  Elimination.projectedPoly (energy n) none (order n) p

theorem readout_ne_zero (p : Poly n) : readout p ≠ 0 :=
  Elimination.projectedPoly_ne_zero _ _ _ _

theorem readout_degree (p : Poly n) :
    (readout p).natDegree ≤ order n ^ (2 * n + 2) := by
  simpa only [card_index, Nat.add_assoc, Nat.reduceAdd, readout] using
    Elimination.projectedPoly_degree (energy n) none (order n) p

theorem exists_recovery (n : ℕ) :
    ∃ y : Index n → ℝ, loss y = 0 ∧ y none = M n ∧
      ∀ p : Poly n, Polynomial.aeval (aeval y p) (readout p) = 0 := by
  have he : Even (order n + 1) := ⟨n * (n - 1) + 1, by unfold order; omega⟩
  obtain ⟨y, _, h⟩ := Elimination.projected_recovery (energy n) none (order n)
    he (by unfold order; omega) (energy_degree n) energy_nonneg
    (region n) (region_compact n) (region_zero n) region_interior
    loss (continuous_loss n) loss_nonneg loss_le_energy (M n)
    (fun _ _ h0 => value_le_M h0) (approach n)
  exact ⟨y, h⟩

end Barrier

/-- The single-determinant polynomial for the ordered maximum. -/
def barrierValuePoly (n : ℕ) : Polynomial ℚ := Barrier.readout (n := n) (X none)

theorem barrierValuePoly_ne_zero (n : ℕ) : barrierValuePoly n ≠ 0 :=
  Barrier.readout_ne_zero _

theorem barrierValuePoly_degree (n : ℕ) :
    (barrierValuePoly n).natDegree ≤ (2 * (n * (n - 1)) + 1) ^ (2 * n + 2) :=
  Barrier.readout_degree _

theorem barrierValuePoly_aeval (n : ℕ) :
    Polynomial.aeval (M n) (barrierValuePoly n) = 0 := by
  obtain ⟨y, _, hy, hall⟩ := Barrier.exists_recovery n
  simpa only [aeval_X, hy, barrierValuePoly] using hall (X none)

theorem barrierValuePoly_eval₂ (n : ℕ) :
    (barrierValuePoly n).eval₂ (algebraMap ℚ ℝ) (M n) = 0 := by
  rw [← Polynomial.aeval_def]
  exact barrierValuePoly_aeval n

end Erdos1045
