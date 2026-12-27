module

public import Diameter.Defs
public import Diameter.BoxTrialMode
import Diameter.BuildGroup0191

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Word Finset

/-- Sum any initial segment of the positive odd multiples of three and their
reflections. Both members of each pair contribute the same amount. -/
theorem V_subsum {m k : ℕ} (hm : 0 < m) (hk : 6 * k - 3 < m)
    (f : Fin (2 * m) → ℝ) :
    (∑ i ∈ range k, gamma (2 * m) (3 * (2 * i + 1)) * power f (3 * (2 * i + 1))) ≤ V f := by
  let _ : NeZero (2 * m) := ⟨by omega⟩
  let F : ℕ → ℝ := fun j => gamma (2 * m) j * power f j
  let L : ℕ → ℕ := fun i => 3 * (2 * i + 1)
  let R : ℕ → ℕ := fun i => 2 * m - L i
  have hL (i : ℕ) (hi : i ∈ range k) : 0 < L i ∧ L i < m := by
    have := mem_range.mp hi
    unfold L
    omega
  have hR (i : ℕ) (hi : i ∈ range k) : m < R i ∧ R i < 2 * m := by
    have := hL i hi
    unfold R
    omega
  have hdis : Disjoint ((range k).image L) ((range k).image R) := by
    rw [disjoint_left]
    intro j hj hj'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨l, hl, he⟩ := mem_image.mp hj'
    exact ((hL i hi).2.trans (hR l hl).1).ne he.symm
  have hsub : (range k).image L ∪ (range k).image R ⊆ range (2 * m) := by
    intro j hj
    apply mem_range.mpr
    rcases mem_union.mp hj with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have := hL i hi
      omega
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact (hR i hi).2
  have h₁ : Set.InjOn L ↑(range k) := by
    intro i _ j _ hij
    unfold L at hij
    omega
  have h₂ : Set.InjOn R ↑(range k) := by
    intro i hi j hj hij
    have hi' := hL i hi
    have hj' := hL j hj
    unfold R at hij
    unfold L at hij hi' hj'
    omega
  have he : ∑ i ∈ range k, F (R i) = ∑ i ∈ range k, F (L i) := by
    refine sum_congr rfl fun i hi => ?_
    have hh := hL i hi
    have ho : Odd (L i) := Odd.mul (by decide : Odd 3) ⟨i, rfl⟩
    unfold R F
    rw [gamma_reflect ho (by omega), power_reflect f (by omega)]
  have hs : ∑ j ∈ (range k).image L ∪ (range k).image R, F j ≤
      ∑ j ∈ range (2 * m), F j :=
    sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => mul_nonneg (gamma_nonneg _ _) (power_nonneg _ _))
  rw [sum_union hdis, sum_image h₁, sum_image h₂, he] at hs
  have hv : (∑ j ∈ range (2 * m), F j) = 2 * V f := by
    rw [sum_range, V_eq_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold F
    ring
  change (∑ i ∈ range k, F (L i)) ≤ V f
  linarith

theorem trial_sum {m k : ℕ} (hm : 3 ≤ m) (hk : 13 * (6 * k - 3) ≤ 4 * (2 * m)) :
    (∑ i ∈ range k, (1 / (3 * ((2 * i + 1 : ℕ) : ℝ) + 1) - 1 / ((2 * m : ℕ) : ℝ)) /
      ((2 * i + 1 : ℕ) : ℝ) ^ 2) ≤ score (canonical m) := by
  refine le_trans ?_ (V_subsum (k := k) (m := m) (by omega) (by omega) (field (canonical m)))
  refine sum_le_sum fun i hi => ?_
  have := mem_range.mp hi
  exact trial_mode hm ⟨i, rfl⟩ (by omega)

theorem trial_lower {m : ℕ} (hm : 64 ≤ m) : 0.256 < score (canonical m) := by
  have h := trial_sum (k := 7) (m := m) (by omega) (by omega)
  have hn : (128 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 128 ≤ 2 * m by omega)
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 128) hn
  apply lt_of_lt_of_le _ h
  norm_num [sum_range_succ] at h₁ ⊢
  linarith

theorem trial_tail {m : ℕ} (hm : 2048 ≤ m) :
    0.2652 < score (canonical m) - 27 / ((2 * m : ℕ) : ℝ) ^ 2 := by
  have h := trial_sum (k := 9) (m := m) (by omega) (by omega)
  have hn : (4096 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 4096 ≤ 2 * m by omega)
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4096) hn
  have h₂ := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 27)
    (by norm_num : (0 : ℝ) < 4096 ^ 2) (pow_le_pow_left₀ (by norm_num) hn 2)
  norm_num [sum_range_succ] at h h₁ h₂ ⊢
  linarith

end Erdos1045.Box
