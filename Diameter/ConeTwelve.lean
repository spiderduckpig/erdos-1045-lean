module

public import Diameter.ConeSplits

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Perimeter

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {W : ℕ → ℝ} {q q' w : ℝ}

omit [NeZero n] in
theorem low_weight (hn : 128 ≤ n) {k : ℕ} (hk : k ≤ 12) : weight n k = 1 :=
  ite_eq_right (by omega)

theorem sum_first_six (hn : 128 ≤ n) (hi : Function.Injective z) :
    ∑ k ∈ Icc 1 6, V z 1 k ≤ totalEntropy z := by
  have hh : Icc 1 6 ⊆ layers n := fun k hk => by
    have := mem_Icc.mp hk
    exact mem_layers.mpr ⟨by omega, by omega⟩
  refine le_trans (b := ∑ k ∈ Icc 1 6, weight n k * V z 1 k) ?_ ?_
  · apply le_of_eq
    refine sum_congr rfl fun k hk => ?_
    have := mem_Icc.mp hk
    rw [low_weight hn (by omega : k ≤ 12), one_mul]
  · exact sum_le_sum_of_subset_of_nonneg hh fun k hk _ => mul_nonneg (weight_pos n k).le
      (V_nonneg hi one_pos (mem_layers.mp hk).1 (mem_layers.mp hk).2)

theorem transfer_of_twelve (hn : 128 ≤ n) (hi : Function.Injective z)
    (hpos : ∀ k, 0 ≤ W k) (hsupp : ∀ k, 12 < k → W k = 0)
    (hw : ∑ k ∈ Icc 1 12, W k ≤ w) (hw' : 0 ≤ w) (hq : 0 ≤ q')
    (hc : ∑ k ∈ Icc 1 12, W k * excess z k ≤
      q * V z 1 1 + q' * ((∑ k ∈ Icc 1 6, V z 1 k) - V z 1 1)) :
    Transfer z W w q q' := by
  have hh : Icc 1 12 ⊆ layers n := fun k hk => by
    have := mem_Icc.mp hk
    exact mem_layers.mpr ⟨by omega, by omega⟩
  have he : ∑ k ∈ layers n, weighted n W k * angular z k =
      ∑ k ∈ Icc 1 12, W k * angular z k := by
    rw [← sum_subset hh (f := fun k => weighted n W k * angular z k) (by
      intro k hk h
      have := mem_layers.mp hk
      simp only [mem_Icc, not_and] at h
      rw [weighted, hsupp k (by omega), mul_zero, zero_mul])]
    exact sum_congr rfl fun k hk => by
      rw [weighted, low_weight hn (mem_Icc.mp hk).2, one_mul]
  have ha := angular_nonneg z 1
  have hs : ∑ k ∈ Icc 1 12, W k * angular z k ≤
      (∑ k ∈ Icc 1 12, W k) * angular z 1 + ∑ k ∈ Icc 1 12, W k * excess z k := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [show angular z k - angular z 1 ≤ excess z k from le_max_right _ _])
      (hpos k)
  have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Transfer, he, edgeAngle]
  linarith only [hs, hc, mul_le_mul_of_nonneg_right hw ha,
    mul_le_mul_of_nonneg_right hn' (mul_nonneg hw' ha),
    mul_le_mul_of_nonneg_left (sum_first_six hn hi) hq]

theorem rough_transfer (hn : 128 ≤ n) (ho : BoundaryOrder z) (hi : Function.Injective z) :
    Transfer z roughWeight 3.675 0.06 0.12 := by
  refine transfer_of_twelve hn hi ?_ ?_ ?_ (by norm_num) (by norm_num)
    (twelve_of_polygon hn ho hi).costs.1
  · intro k
    unfold roughWeight
    repeat' first | exact le_rfl | apply ite_nonneg | norm_num
  · intro k hk
    unfold roughWeight
    simp only [ite_eq_right (by omega : k ≠ 1),
      ite_eq_right (by omega : k ≠ 2),
      ite_eq_right (by omega : k ≠ 3),
      ite_eq_right (by omega : k ≠ 4),
      ite_eq_right (by omega : k ≠ 5),
      ite_eq_right (by omega : k ≠ 6),
      ite_eq_right (by omega : k ≠ 7),
      ite_eq_right (by omega : k ≠ 8),
      ite_eq_right (by omega : k ≠ 9),
      ite_eq_right (by omega : k ≠ 10),
      ite_eq_right (by omega : k ≠ 11),
      ite_eq_right (by omega : k ≠ 12)]
  · norm_num [sum_twelve, roughWeight]

theorem fine_transfer (hn : 128 ≤ n) (ho : BoundaryOrder z) (hi : Function.Injective z) :
    Transfer z fineWeight 1.31 0.01 0.005 := by
  refine transfer_of_twelve hn hi ?_ ?_ ?_ (by norm_num) (by norm_num)
    (twelve_of_polygon hn ho hi).costs.2.1
  · intro k
    unfold fineWeight
    repeat' first | exact le_rfl | apply ite_nonneg | norm_num
  · intro k hk
    unfold fineWeight
    simp only [ite_eq_right (by omega : k ≠ 1),
      ite_eq_right (by omega : k ≠ 2),
      ite_eq_right (by omega : k ≠ 3),
      ite_eq_right (by omega : k ≠ 4)]
  · norm_num [sum_twelve, fineWeight]

theorem cut_transfer (hn : 128 ≤ n) (ho : BoundaryOrder z) (hi : Function.Injective z) :
    Transfer z cutWeight 1.645 0.012 0.012 := by
  refine transfer_of_twelve hn hi ?_ ?_ ?_ (by norm_num) (by norm_num)
    (twelve_of_polygon hn ho hi).costs.2.2
  · intro k
    unfold cutWeight
    split <;> positivity
  · intro k hk
    exact ite_eq_right (by omega)
  · norm_num [sum_twelve, cutWeight]

end Erdos1045.Cone
