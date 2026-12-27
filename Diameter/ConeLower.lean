module

public import Diameter.ConeSecond
public import Diameter.ConeCutLayers
import Diameter.BuildAfterWordRecover

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Finset Perimeter

variable {n k : ℕ} [NeZero n] {z : Fin n → ℂ}

/-- The squared error of a chord relative to its reference direction is
controlled by the edge energy on the corresponding arc. -/
theorem error_arc (hk : k ∈ layers n) (i : Fin n) (z : Fin n → ℂ) :
    sin (angle n k) * ‖ratio z k i - 1‖ ≤
      sin (angle n 1) * ∑ j ∈ arc i k, ‖ratio z 1 j - 1‖ := by
  obtain ⟨hk₀,hk₁⟩ := mem_layers.mp hk
  have h₁ : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have hkn : k ≤ n := by omega
  have hmul (k : ℕ) (hk : k ∈ layers n) (j : Fin n) :
      displacement (regular n) k j * (ratio z k j - 1) =
        displacement z k j - displacement (regular n) k j := by
    rw [ratio, chord, mul_sub, mul_one, mul_div_cancel₀ _ (regular_gap_ne hk j)]
  have he : ∑ j ∈ arc i k, displacement (regular n) 1 j * (ratio z 1 j - 1) =
      displacement (regular n) k i * (ratio z k i - 1) := by
    simp only [hmul 1 h₁, hmul k hk, sum_sub_distrib, telescope _ i hkn]
  have h := norm_sum_le (arc i k) (fun j => displacement (regular n) 1 j * (ratio z 1 j - 1))
  rw [he, norm_mul, regular_gap hk] at h
  simp only [norm_mul, regular_gap h₁, ← Finset.mul_sum] at h
  linarith only [h]

private theorem sine_lower (hn : 128 ≤ n) (hk : k ∈ layers n) (hk' : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ 0.652 < k * (c * 0.53)^2 ∧
      c * k * sin (angle n 1) ≤ sin (angle n k) := by
  have ha := angle_pos (n := n) (mem_layers.mp hk).1
  have he : (k : ℝ) * sin (angle n 1) ≤ angle n k := by
    rw [angle_mul n k]
    exact mul_le_mul_of_nonneg_left (sin_le (angle_pos (by omega)).le) (Nat.cast_nonneg _)
  by_cases h : k ≤ 5
  · have hk₀ : (3:ℝ) ≤ k := by exact_mod_cast hk'
    have hk₁ : (k:ℝ) ≤ 5 := by exact_mod_cast h
    have hh : angle n k ≤ 0.125 := by linarith only [hk₁, angle_small hn k]
    refine ⟨0.99, by norm_num, by linarith only [hk₀], ?_⟩
    linarith only [he, ha, lower_sin ha.le hh]
  · have hk₀ : (6:ℝ) ≤ k := by exact_mod_cast (show 6 ≤ k by omega)
    have hc : 0.636 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_d4])
    refine ⟨0.636, by norm_num, by linarith only [hk₀], ?_⟩
    linarith only [he, mul_le_mul_of_nonneg_right hc ha.le,
      mul_le_sin ha.le (angle_le (mem_layers.mp hk).2)]

theorem radius_third (hn : 128 ≤ n) (hi : Function.Injective z)
    (hH : edgeAngle z ≤ 1.985) (hu : V z 1 1 ≤ 0.20)
    (hk : k ∈ layers n) (hk' : 3 ≤ k) (i : Fin n) :
    0.47 ≤ ‖ratio z k i‖ := by
  obtain ⟨c,hc,hc₁,hc₂⟩ := sine_lower hn hk hk'
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (mem_layers.mp hk).1
  have h₁ : 0 < sin (angle n 1) := sin_angle_pos (by omega) (by omega)
  have he := error_arc hk i z
  have he' : c * k * ‖ratio z k i - 1‖ ≤ ∑ j ∈ arc i k, ‖ratio z 1 j - 1‖ := by
    apply le_of_mul_le_mul_left _ h₁
    linarith only [he, mul_le_mul_of_nonneg_right hc₂ (norm_nonneg (ratio z k i - 1))]
  have hs : ∑ j ∈ arc i k, ‖ratio z 1 j - 1‖^2 ≤ 0.652 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans
      (edge_energy hn hi hH hu)
  have ht := sum_mul_sq_le_sq_mul_sq (arc i k) (fun _ => (1:ℝ)) (fun j => ‖ratio z 1 j - 1‖)
  have hkn := (mem_layers.mp hk).2
  simp only [one_mul, one_pow, sum_const, arc_card i (by omega : k ≤ n), nsmul_eq_mul, mul_one] at ht
  by_contra! h
  have hg : 0.53 ≤ ‖ratio z k i - 1‖ := by
    have h' := norm_sub_norm_le (1:ℂ) (ratio z k i)
    rw [norm_one, norm_sub_rev] at h'
    linarith
  have hg' := (mul_le_mul_of_nonneg_left hg (mul_nonneg hc.le hk₀.le)).trans he'
  have h₀ : 0 ≤ c * k * 0.53 := by positivity
  linarith only [ht, mul_le_mul_of_nonneg_left hs hk₀.le, pow_le_pow_left₀ h₀ hg' 2,
    mul_lt_mul_of_pos_left hc₁ hk₀]

theorem all_radii (hn : 128 ≤ n) (hf : Feasible z) (hi : Function.Injective z)
    (hH : edgeAngle z ≤ 1.985) (hu : V z 1 1 ≤ 0.20) : RadiusBounds z := by
  intro k hk i
  have hk₀ := (mem_layers.mp hk).1
  by_cases he : k = 1
  · subst k
    have hr := edge_radius (by omega) hi hu i
    exact ⟨by linarith [hr.1], hr.2.le⟩
  refine ⟨?_, radius_fine hn hf hi (by linarith) hk (by omega) i⟩
  by_cases hk₂ : k = 2
  · subst k
    exact radius_second hn hi hH hu i
  · exact radius_third hn hi hH hu hk (by omega) i

end Erdos1045.Cone
