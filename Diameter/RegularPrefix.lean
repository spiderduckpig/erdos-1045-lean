module

public import Diameter.Defs
public import Diameter.OddScale
public import Diameter.RegularEntropy

/-!
# The last chord layer at equality

In odd orders the last layer is bounded by feasibility, so strict entropy
control of the earlier layers suffices to recover the whole distance matrix.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

open Finset Perimeter OddCase
open scoped Real Fin.NatCast

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {R S : ℝ}

private theorem log_X_decreases (hz : Function.Injective z) (hR : 0 < R) (hrs : R < S)
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ n / 2) (i : Fin n) :
    Real.log (X z S k i) < Real.log (X z R k i) := by
  apply Real.log_lt_log (X_pos hz (hR.trans hrs) hk hk' i)
  have hs := sin_angle_pos hk hk'
  have hd : 0 < 2 * R * Real.sin (angle n k) := by positivity
  have ht := (lt_div_iff₀ hd).mp (X_pos hz hR hk hk' i)
  rw [zero_mul] at ht
  exact div_lt_div_of_pos_left ht hd
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hrs zero_lt_two) hs)

private theorem odd_last_layer_Y_nonpos (hn : 3 ≤ n) (ho : Odd n) (hf : Feasible z) :
    Y z (Real.cos (π / (2 * n)))⁻¹ (n / 2) ≤ 0 := by
  have hc := regular_cos_pos (n := n) (by omega)
  have hd : 2 * (Real.cos (π / (2 * n)))⁻¹ * Real.sin (angle n (n / 2)) = 2 := by
    have h := regularDiameter_odd ho
    change 2 * Real.sin (angle n (n / 2)) = _ at h
    rw [mul_right_comm, h, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
  refine sum_nonpos fun i _ => sub_nonpos.mpr ?_
  rw [X, hd, div_le_one zero_lt_two]
  exact hf _ _

private theorem regular_prefix_V_nonneg (hz : Function.Injective z) (hR : 0 < R) :
    0 ≤ ∑ k ∈ Ico 1 (n / 2), V z R k :=
  sum_nonneg fun _ hk => V_nonneg hz hR (mem_Ico.mp hk).1 (mem_Ico.mp hk).2.le

/-- At an optimum the preceding layers have nonnegative log sum at the
odd diameter-two comparison radius. A nonpositive sum at a smaller radius
is impossible whenever any such layer is present. -/
theorem Optimal.oddRegular_distances_of_prefix_entropy (hz : Optimal z)
    (hn : 3 ≤ n) (ho : Odd n) (hR : 0 < R)
    (hs : R ≤ (Real.cos (π / (2 * n)))⁻¹)
    {ε : ℝ} (hε : 0 < ε)
    (he : (∑ k ∈ Ico 1 (n / 2), ∑ i, Real.log (X z R k i)) ≤
      -ε * ∑ k ∈ Ico 1 (n / 2), V z R k) :
    ∀ i j, ‖z i - z j‖ = ‖oddRegular n i - oddRegular n j‖ := by
  let S := (Real.cos (π / (2 * n)))⁻¹
  have hp : 0 < S := hR.trans_le hs
  have hwt (k : ℕ) : weight n k = 1 := by
    have h := Nat.odd_iff.mp ho
    exact ite_eq_right (by omega)
  have hd : S ^ (n * (n - 1)) * (n : ℝ) ^ n ≤ Δ z := by
    have h := hz.maximal (oddRegular_feasible hn ho)
    unfold oddRegular at h
    rw [Δ_scaled_regular, Complex.norm_of_nonneg hp.le] at h
    exact h
  have hlog := Real.log_le_log (by positivity) hd
  rw [← sub_nonneg, log_Δ_eq_layers hz.injective hp] at hlog
  simp_rw [hwt, one_mul] at hlog
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top (by omega : 1 ≤ n / 2),
    log_sum_eq z S (n / 2)] at hlog
  have hl : Y z S (n / 2) ≤ 0 := odd_last_layer_Y_nonpos hn ho hz.1
  have hvl := V_nonneg hz.injective hp (show 0 < n / 2 by omega) le_rfl
  have ha : 0 ≤ ∑ k ∈ Ico 1 (n / 2), ∑ i, Real.log (X z S k i) := by
    linarith only [hlog, hl, hvl]
  have heS : (∑ k ∈ Ico 1 (n / 2), ∑ i, Real.log (X z S k i)) ≤
      -ε * ∑ k ∈ Ico 1 (n / 2), V z S k := by
    rcases (show R ≤ S from hs).lt_or_eq with hlt | heq
    · by_cases hhalf : n / 2 = 1
      · simp [hhalf]
      have hne : (Ico 1 (n / 2)).Nonempty := ⟨1, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      have ht : (∑ k ∈ Ico 1 (n / 2), ∑ i, Real.log (X z S k i)) <
          ∑ k ∈ Ico 1 (n / 2), ∑ i, Real.log (X z R k i) :=
        sum_lt_sum_of_nonempty hne fun k hk =>
          sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
            log_X_decreases hz.injective hR hlt (mem_Ico.mp hk).1 (mem_Ico.mp hk).2.le i
      exact (ha.not_gt (ht.trans_le (he.trans
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le)
          (regular_prefix_V_nonneg hz.injective hR))))).elim
    · rwa [← heq]
  have hv : (∑ k ∈ Ico 1 (n / 2), V z S k) = 0 := by
    refine le_antisymm ?_ (regular_prefix_V_nonneg hz.injective hp)
    by_contra! h
    linarith only [heS, ha, mul_pos hε h]
  rw [hv, mul_zero] at heS
  apply regular_distances_of_zero_entropy hz.injective hp
  simp_rw [hwt, one_mul]
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top (by omega : 1 ≤ n / 2), hv]
  linarith only [hlog, hl, heS, hvl]

end Erdos1045
