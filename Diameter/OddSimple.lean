module

public import Diameter.Defs
public import Diameter.Odd
public import Diameter.PerimeterBoundary

/-!
# Truncated chord estimates for the first four layers

Use the splits 2 = 1+1, 3 = 1+2 and 4 = 2+2.  The costs of the transfers
are paid for by the entropies of the first two chord layers.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase

open Finset Perimeter Real

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {R : ℝ}
variable {K L A B C D : ℝ}

theorem double_layer (ho : BoundaryOrder z) (hz : Function.Injective z) (hR : 0 < R)
    {k : ℕ} (hk : 0 < k) (hk' : k + k ≤ n / 2)
    (hK : Simple (angle n k) K) (hA : K ≤ A * cos (angle n k)) :
    Y z R (k+k) ≤ Y z R k + A * V z R k := by
  have h := cone_split ho hz hR hk hk hk' hK hK
  have hs := sin_angle_pos (n := n) hk (by omega)
  have ht := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hA (V_nonneg hz hR hk (by omega))) hs.le
  apply le_of_mul_le_mul_left _ (sin_angle_pos (Nat.add_pos_left hk _) hk')
  rw [angle_add, sin_add] at h ⊢
  linarith only [h, ht]

/-- Costs needed to pass from the first two layers to the third. -/
structure ThirdCosts (n : ℕ) (K L A C D : ℝ) : Prop where
  first : sin (angle n 1) * L + sin (angle n 2) * cos (angle n 1) * A ≤
    sin (angle n 3) * C
  second : sin (angle n 2) * K ≤ sin (angle n 3) * D

theorem third_layer (hn : 6 ≤ n) (ho : BoundaryOrder z) (hz : Function.Injective z)
    (hR : 0 < R) (hY : Y z R 1 = 0) (hK : Simple (angle n 1) K)
    (hL : Simple (angle n 2) L) (hA : Y z R 2 ≤ A * V z R 1)
    (hc : ThirdCosts n K L A C D) :
    Y z R 3 ≤ C * V z R 1 + D * V z R 2 := by
  have h := cone_split ho hz hR (by decide : 0 < 1) (by decide : 0 < 2)
    (by omega) hK hL
  rw [hY, mul_zero, zero_add] at h
  have hcos : 0 ≤ cos (angle n 1) :=
    cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans
      (angle_pos (by decide : 0 < 1)).le, angle_le (by omega)⟩
  have h₂ := (sin_angle_pos (n := n) (by decide : 0 < 2) (by omega)).le
  have h₃ := sin_angle_pos (n := n) (by decide : 0 < 3) (by omega)
  have hv₁ := V_nonneg hz hR (by decide : 0 < 1) (by omega)
  have hv₂ := V_nonneg hz hR (by decide : 0 < 2) (by omega)
  apply le_of_mul_le_mul_left _ h₃
  norm_num only [Nat.reduceAdd] at h
  linarith only [h, mul_le_mul_of_nonneg_left hA (mul_nonneg h₂ hcos),
    mul_le_mul_of_nonneg_right hc.first hv₁, mul_le_mul_of_nonneg_right hc.second hv₂]

theorem Y_two_le (hn : 4 ≤ n) (ho : BoundaryOrder z) (hz : Function.Injective z)
    (hR : 0 < R) (hY : Y z R 1 = 0) (hK : Simple (angle n 1) K)
    (hA : K ≤ A * cos (angle n 1)) :
    Y z R 2 ≤ A * V z R 1 := by
  simpa only [hY, zero_add] using
    double_layer ho hz hR (by decide : 0 < 1) (by omega) hK hA

theorem prefix_two_le (hn : n / 2 = 3) (ho : BoundaryOrder z) (hz : Function.Injective z)
    (hR : 0 < R) (hY : Y z R 1 = 0) (hK : Simple (angle n 1) K)
    (hA : K ≤ A * cos (angle n 1)) (ha : A ≤ 1) :
    (∑ k ∈ Ico 1 (n / 2), ∑ i, log (X z R k i)) ≤ 0 := by
  have h₂ := Y_two_le (by omega) ho hz hR hY hK hA
  have hv₁ := V_nonneg hz hR (by decide : 0 < 1) (by omega)
  have hv₂ := V_nonneg hz hR (by decide : 0 < 2) (by omega)
  rw [hn, show Ico 1 3 = ({1, 2} : Finset ℕ) by decide, sum_pair (by decide)]
  simp_rw [log_sum_eq]
  linarith only [hY, h₂, hv₂, mul_le_mul_of_nonneg_right ha hv₁]

theorem prefix_three_le (hn : n / 2 = 4) (ho : BoundaryOrder z) (hz : Function.Injective z)
    (hR : 0 < R) (hY : Y z R 1 = 0) (hK : Simple (angle n 1) K)
    (hL : Simple (angle n 2) L) (hA : K ≤ A * cos (angle n 1))
    (hc : ThirdCosts n K L A C D) (ha : A + C ≤ 1) (hd : D ≤ 1) :
    (∑ k ∈ Ico 1 (n / 2), ∑ i, log (X z R k i)) ≤ 0 := by
  have h₂ := Y_two_le (by omega) ho hz hR hY hK hA
  have h₃ := third_layer (by omega) ho hz hR hY hK hL h₂ hc
  have hv₁ := V_nonneg hz hR (by decide : 0 < 1) (by omega)
  have hv₂ := V_nonneg hz hR (by decide : 0 < 2) (by omega)
  have hv₃ := V_nonneg hz hR (by decide : 0 < 3) (by omega)
  rw [hn, show Ico 1 4 = ({1, 2, 3} : Finset ℕ) by decide,
    sum_insert (by decide), sum_pair (by decide)]
  simp_rw [log_sum_eq]
  linarith only [hY, h₂, h₃, hv₃, mul_le_mul_of_nonneg_right ha hv₁,
    mul_le_mul_of_nonneg_right hd hv₂]

theorem prefix_four_le (hn : n / 2 = 5) (ho : BoundaryOrder z) (hz : Function.Injective z)
    (hR : 0 < R) (hY : Y z R 1 = 0) (hK : Simple (angle n 1) K)
    (hL : Simple (angle n 2) L) (hA : K ≤ A * cos (angle n 1))
    (hB : L ≤ B * cos (angle n 2)) (hc : ThirdCosts n K L A C D)
    (ha : 2 * A + C ≤ 1) (hd : B + D ≤ 1) :
    (∑ k ∈ Ico 1 (n / 2), ∑ i, log (X z R k i)) ≤ 0 := by
  have h₂ := Y_two_le (by omega) ho hz hR hY hK hA
  have h₃ := third_layer (by omega) ho hz hR hY hK hL h₂ hc
  have h₄ := double_layer ho hz hR (by decide : 0 < 2) (by omega) hL hB
  norm_num only [Nat.reduceAdd] at h₄
  have hv₁ := V_nonneg hz hR (by decide : 0 < 1) (by omega)
  have hv₂ := V_nonneg hz hR (by decide : 0 < 2) (by omega)
  have hv₃ := V_nonneg hz hR (by decide : 0 < 3) (by omega)
  have hv₄ := V_nonneg hz hR (by decide : 0 < 4) (by omega)
  rw [hn, show Ico 1 5 = ({1, 2, 3, 4} : Finset ℕ) by decide,
    sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  simp_rw [log_sum_eq]
  linarith only [hY, h₂, h₃, h₄, hv₃, hv₄, mul_le_mul_of_nonneg_right ha hv₁,
    mul_le_mul_of_nonneg_right hd hv₂]

end Erdos1045.OddCase
