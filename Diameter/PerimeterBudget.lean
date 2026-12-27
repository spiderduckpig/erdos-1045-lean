module

public import Diameter.PerimeterCost
public import Diameter.RegularSlots

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter.Uniform

open Real Finset OddCase

variable {n j : ℕ} [NeZero n]

theorem prefix_estimate (hn : 256 ≤ n) (hj : 0 < j) (hj' : j ≤ n/4)
    (hslots : (∑ k ∈ Ioc (max 12 j) (n/4), mass j k * majorant (frac n j) (frac n k)) ≤
      1.013 * (terminal (frac n j) - start j (frac n j))) :
    prefixCost n (n/4) (beta n) (price n) j +
      shortCharge n (n/4) (fun _ ↦ 1.5) j ≤ budget j := by
  have hparts : Ioc j (n/4) = Ioc j 12 ∪ Ioc (max 12 j) (n/4) := by
    ext k
    simp only [mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Ioc j 12) (Ioc (max 12 j) (n/4)) := by
    rw [Finset.disjoint_left]
    intro k he ht
    simp only [mem_Ioc] at he ht
    omega
  have he : (∑ k ∈ Ioc j 12, contribution n j k) ≤ scale (frac n j) * early j 12 := by
    rw [← early_sum, mul_sum]
    apply sum_le_sum
    intro k hk
    obtain ⟨hjk, hk'⟩ := mem_Ioc.mp hk
    exact contribution_early hn hj hjk (by omega)
  have ht : (∑ k ∈ Ioc (max 12 j) (n/4), contribution n j k) ≤
      scale (frac n j) * (1.013 * (terminal (frac n j) - start j (frac n j))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hslots (scale_nonneg _))
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    obtain ⟨hjk, hk'⟩ := mem_Ioc.mp hk
    exact contribution_tail hj (by omega) hk'
  have hb : prefixCost n (n/4) (beta n) (price n) j ≤
      scale (frac n j) * unitCost j (frac n j) := by
    rw [cost_eq_sum, hparts, sum_union hd, unitCost, mul_add, add_comm]
    exact add_le_add ht he
  exact (add_le_add hb (charge_upper hj hj')).trans (slots_dispatch hn hj hj')

end Erdos1045.Perimeter.Uniform
