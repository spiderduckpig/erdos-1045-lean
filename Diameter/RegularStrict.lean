module

public import Diameter.Defs
public import Diameter.RegularShift
public import Diameter.RegularEntropy

/-!
# Strictness at price coefficient one

The largest layer K with nonzero entropy contributes nothing to the cost
of bounding the moments through K. Every higher layer is regular. Therefore
even a non-strict certificate forces strict loss unless all distances agree
with the reference polygon.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Real Finset

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {R r : ℝ}

theorem Y_eq_zero_of_V_eq_zero (hz : Function.Injective z) (hR : 0 < R)
    {k : ℕ} (hk : k ∈ layers n) (hv : V z R k = 0) :
    Y z R k = 0 := by
  have hp (i : Fin n) := X_pos hz hR (mem_layers.mp hk).1 (mem_layers.mp hk).2 i
  have hf := (sum_eq_zero_iff_of_nonneg fun i _ => phi_nonneg (hp i)).mp hv
  refine sum_eq_zero fun i _ => sub_eq_zero.mpr ?_
  by_contra he
  exact (sub_pos.mpr (log_lt_sub_one_of_pos (hp i) he)).ne' (hf i (mem_univ i))

theorem strict_moments (ho : BoundaryOrder z) (hz : Function.Injective z)
    (hR : 0 < R) (hY : Y z R 1 = 0) (hcert : Certified n r) (hr : r ≤ 1)
    (hv : 0 < ∑ k ∈ layers n, weight n k * V z R k) :
    (∑ k ∈ layers n, weight n k * Y z R k) <
      ∑ k ∈ layers n, weight n k * V z R k := by
  have hv0 (k : ℕ) (hk : k ∈ layers n) : 0 ≤ V z R k :=
    V_nonneg hz hR (mem_layers.mp hk).1 (mem_layers.mp hk).2
  have hvw (k : ℕ) (hk : k ∈ layers n) : 0 ≤ weight n k * V z R k :=
    mul_nonneg (weight_pos n k).le (hv0 k hk)
  let s := (layers n).filter (fun k => 0 < V z R k)
  have hne : s.Nonempty := by
    by_contra h
    refine hv.ne' (sum_eq_zero fun k hk => ?_)
    have ht : ¬0 < V z R k := fun hp => h ⟨k, mem_filter.mpr ⟨hk, hp⟩⟩
    rw [(hv0 k hk).antisymm (not_lt.mp ht) |>.symm, mul_zero]
  let K := s.max' hne
  have hmem : K ∈ layers n ∧ 0 < V z R K := mem_filter.mp (s.max'_mem hne)
  obtain ⟨hK₁, hK₂⟩ := mem_layers.mp hmem.1
  have hsub : Icc 1 K ⊆ layers n := Icc_subset_Icc_right hK₂
  have hy : (∑ k ∈ Icc 1 K, weight n k * Y z R k) =
      ∑ k ∈ layers n, weight n k * Y z R k := by
    apply sum_subset hsub
    intro k hk hn
    have ht : ¬0 < V z R k := by
      intro hp
      have hks : k ∈ s := mem_filter.mpr ⟨hk, hp⟩
      exact hn (mem_Icc.mpr ⟨(mem_layers.mp hk).1, s.le_max' k hks⟩)
    rw [Y_eq_zero_of_V_eq_zero hz hR hk ((not_lt.mp ht).antisymm (hv0 k hk)), mul_zero]
  rw [← hy]
  calc
    _ ≤ r * ∑ k ∈ Ico 1 K, weight n k * V z R k :=
      prefix_moments ho hz hR hY hcert K hK₂
    _ ≤ ∑ k ∈ Ico 1 K, weight n k * V z R k :=
      mul_le_of_le_one_left (sum_nonneg fun k hk =>
        hvw k (hsub (mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le⟩))) hr
    _ < ∑ k ∈ Icc 1 K, weight n k * V z R k := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top hK₁]
      exact lt_add_of_pos_right _ (mul_pos (weight_pos n K) hmem.2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hvw k hk

/-- The coefficient may depend on the polygon. It stays positive for
each individual polygon even when the certified row bound is exactly one. -/
theorem exists_positive_entropy (ho : BoundaryOrder z) (hz : Function.Injective z)
    (hR : 0 < R) (hY : Y z R 1 = 0) (hcert : Certified n r) (hr : r ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧
      (∑ k ∈ Icc 1 (n / 2), weight n k * ∑ i, log (X z R k i)) ≤
        -ε * ∑ k ∈ Icc 1 (n / 2), weight n k * V z R k := by
  let L := ∑ k ∈ layers n, weight n k * ∑ i, log (X z R k i)
  let T := ∑ k ∈ layers n, weight n k * V z R k
  change ∃ ε : ℝ, 0 < ε ∧ L ≤ -ε * T
  rcases (show 0 ≤ T from OddCase.total_V_nonneg hz hR).eq_or_lt with he | hp
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [← he, mul_zero]
    exact log_nonpos ho hz hR hY hcert hr
  · have hL : L < 0 := by
      unfold L
      simp_rw [log_sum_eq, mul_sub, sum_sub_distrib]
      exact sub_neg.mpr (strict_moments ho hz hR hY hcert hr hp)
    refine ⟨-L / T, div_pos (neg_pos.mpr hL) hp, ?_⟩
    rw [neg_div, neg_neg, div_mul_cancel₀ _ hp.ne']

/-- Equality in the perimeter comparison determines the whole distance
matrix, for either parity and for any certified coefficient at most one. -/
theorem regular_distances_of_certified (ho : BoundaryOrder z) (hz : Function.Injective z)
    (hR : 0 < R) (hY : Y z R 1 = 0) (hcert : Certified n r) (hr : r ≤ 1)
    (hd : R ^ (n * (n - 1)) * (n : ℝ) ^ n ≤ Δ z) :
    ∀ i j, ‖z i - z j‖ = ‖(R : ℂ) * regular n i - (R : ℂ) * regular n j‖ := by
  obtain ⟨_, hε, he⟩ := exists_positive_entropy ho hz hR hY hcert hr
  exact regular_distances_of_entropy hz hR hε he hd

end Erdos1045.Perimeter
