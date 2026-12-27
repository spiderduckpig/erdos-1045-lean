module

public import Diameter.PerimeterCapacity
public import Diameter.RegularPriceEnvelope

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter.Uniform

open Real Finset OddCase

variable {n k : ℕ} [NeZero n]

def price (n l : ℕ) : ℝ := (priceNum ((4096*l+n-1)/n) : ℝ) / 10^12

theorem price_nonneg (n k : ℕ) : 0 ≤ price n k := by unfold price; positivity

private theorem first_price_table :
    QI.allN (fun i => decide (priceNum (i+1) ≤ 28 * 10^10)) 16 = true := by
  decide +kernel

theorem first_price (hn : 256 ≤ n) : price n 1 ≤ 0.28 := by
  let k := (4096*1 + n - 1)/n
  obtain ⟨hlo, _, _, _⟩ := priceIndex_spec (l := 1) (by decide) (show 4*1 ≤ n by omega)
  have hhi : k < 17 := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr (by omega)
  change 1 ≤ k at hlo
  have h := QI.allN_iff.mp first_price_table (k-1) (by omega)
  rw [Nat.sub_add_cancel hlo] at h
  have hb : (priceNum k : ℝ) ≤ 28 * 10^10 := by
    exact_mod_cast of_decide_eq_true h
  change (priceNum k : ℝ) / 10^12 ≤ 0.28
  linarith

theorem beta_nonneg (hk : 2 ≤ k) (hk' : k ≤ n/4) : 0 ≤ beta n k :=
  rate_nonneg (step_pos n).le (frac_pos (by omega)) (frac_le hk') (by positivity) (recip_le hk)

theorem super_force (hn : 256 ≤ n) (hk : 2 ≤ k) (hk' : k ≤ n/4) :
    sin (angle n 1) * cos (angle n 1) * beta n k ≤ difference n (super n) k := by
  have hk₀ : 0 < k := by omega
  have hm : frac n (k-1) = frac n k * (1 - 1 / (k:ℝ)) := by
    rw [mul_sub, mul_one, ← step_eq hk₀]
    unfold frac step
    rw [Nat.cast_sub hk₀, Nat.cast_one]
    ring
  have hp : frac n (k+1) = frac n k * (1 + 1 / (k:ℝ)) := by
    rw [mul_add, mul_one, ← step_eq hk₀]
    unfold frac step
    push_cast
    ring
  unfold difference beta super
  rw [hm, hp, angle_one]
  exact solution_force (step_pos n).le (step_le hn) (frac_pos hk₀) (frac_le hk')
    (by positivity) (recip_le hk) (step_eq hk₀)

theorem super_capacity (hk : 2 ≤ k) (hk' : k ≤ n/4) :
    shortWeight n (n/4) (fun _ ↦ 1.5) k + sin (angle n k)^2 * super n k ≤
      beta n k * sin (angle n k) * splitZ n k / 2 := by
  have hZ := splitZ_lower (n := n) (show 1 ≤ k by omega) (by omega)
  rw [angle_one, angle_eq n k] at hZ
  unfold shortWeight super beta
  rw [ite_eq_left hk', angle_eq, show (1.5 : ℝ) = 3/2 by norm_num]
  exact solution_capacity (step_pos n) (frac_pos (by omega)) (frac_le hk')
    (by positivity) (recip_le hk) (step_eq (by omega)) hZ

/-- The same split law works for both parities at every order from 256 on. -/
theorem prefix_spec (hn : 256 ≤ n) :
    Prefix n (n/4) (shortWeight n (n/4) (fun _ ↦ 1.5)) (beta n) (price n) := by
  obtain ⟨hend, hdecr⟩ := super_terminal hn
  refine Prefix.of_super le_rfl ?_ ?_ ?_ hend hdecr ?_ ?_
  · intro j hj
    rw [shortWeight, ite_eq_left (mem_Icc.mp hj).2]
    positivity
  · exact fun k hk => beta_nonneg (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
  · intro l hl
    obtain ⟨hl₁, hl₂⟩ := mem_Ico.mp hl
    exact priceNum_spec hl₁ (by omega)
  · exact fun k hk => super_force hn (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
  · exact fun k hk => super_capacity (mem_Icc.mp hk).1 (mem_Icc.mp hk).2

end Erdos1045.Perimeter.Uniform
