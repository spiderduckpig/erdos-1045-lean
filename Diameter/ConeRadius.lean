module

public import Diameter.ConeLayers
import Diameter.BuildAfterFrozenEdges

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter

theorem tangent_phi {x R : ℝ} (hx : 0 < x) (hR : 0 < R) :
    phi x = phi R + (1 - 1/R) * (x - R) + phi (x/R) := by
  unfold phi
  rw [Real.log_div hx.ne' hR.ne']
  field_simp
  ring

theorem entropy_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) {R : ℝ}
    (hx : ∀ i, 0 < x i) (hR : 1 ≤ R)
    (h : ∑ i ∈ s, phi (x i) ≤ s.card * phi R) :
    ∑ i ∈ s, x i ≤ s.card * R := by
  rcases hR.eq_or_lt with rfl|hR
  · have h₀ : ∑ i ∈ s, phi (x i) ≤ 0 := by simpa [phi] using h
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    have he := (single_le_sum (f := fun i => phi (x i)) (fun i _ => phi_nonneg (hx i)) hi).trans h₀
    have hs := phi_lower (hx i)
    have hn : 0 ≤ 2 * (1 + 2 * x i) := by have := hx i; positivity
    nlinarith only [hs, mul_nonpos_of_nonneg_of_nonpos hn he]
  · have hr := zero_lt_one.trans hR
    have hp : 0 < 1 - 1/R := sub_pos.mpr ((div_lt_one hr).mpr hR)
    have he : ∑ i ∈ s, (phi R + (1 - 1/R) * (x i - R)) ≤ ∑ i ∈ s, phi (x i) := by
      refine sum_le_sum fun i hi => ?_
      rw [tangent_phi (hx i) hr]
      exact le_add_of_nonneg_right (phi_nonneg (div_pos (hx i) hr))
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum, sum_sub_distrib, sum_const,
      nsmul_eq_mul] at he
    apply le_of_mul_le_mul_left _ hp
    linarith only [he, h]

variable {n k : ℕ} [NeZero n] {z : Fin n → ℂ}

theorem norm_displacement (z : Fin n → ℂ) (hk : k ∈ layers n) (i : Fin n) :
    ‖displacement z k i‖ = 2 * sin (angle n k) * ‖ratio z k i‖ := by
  rw [ratio, chord, norm_div, regular_gap hk,
    mul_div_cancel₀ _ (mul_pos two_pos (sin_angle_pos (mem_layers.mp hk).1 (mem_layers.mp hk).2)).ne']

theorem radius_le (hi : Function.Injective z) (hk : k ∈ layers n) (i : Fin n)
    {R : ℝ} (hR : 1 ≤ R) (hu : V z 1 1 ≤ k * phi R) :
    ‖ratio z k i‖ * sin (angle n k) ≤ k * sin (angle n 1) * R := by
  obtain ⟨hk₀,hk₁⟩ := mem_layers.mp hk
  have hkn : k ≤ n := by omega
  have he : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have hs := sin_angle_pos (mem_layers.mp he).1 (mem_layers.mp he).2
  rw [entropy_eq z he] at hu
  have hsum := entropy_sum (arc i k) (fun j => ‖ratio z 1 j‖) (ratio_pos hi he) hR (by
    rw [arc_card i hkn]
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun j _ _ => phi_nonneg (ratio_pos hi he j)) hu)
  rw [arc_card i hkn] at hsum
  have hd := norm_sum_le (arc i k) (displacement z 1)
  rw [telescope z i hkn, norm_displacement z hk] at hd
  simp only [norm_displacement z he, ← Finset.mul_sum] at hd
  linarith only [hd, mul_le_mul_of_nonneg_left hsum hs.le]

theorem edge_phi (hn : 2 ≤ n) (hi : Function.Injective z) (i : Fin n) :
    phi ‖ratio z 1 i‖ ≤ V z 1 1 := by
  have hk : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  rw [entropy_eq z hk]
  exact single_le_sum (f := fun j => phi ‖ratio z 1 j‖)
    (fun j _ => phi_nonneg (ratio_pos hi hk j)) (mem_univ i)

theorem radius_of_entropy {r : ℝ} (hr : 0 < r) (hp : phi r ≤ 0.20) :
    0.492 < r ∧ r < 1.8 := by
  unfold phi at hp
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < 2*r by positivity)
  rw [Real.log_mul two_ne_zero hr.ne'] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < r/2 by positivity)
  rw [Real.log_div hr.ne' two_ne_zero] at h₂
  exact ⟨by linarith only [hp, h₁, log_two_gt_d9], by linarith only [hp, h₂, log_two_lt_d9]⟩

theorem edge_radius (hn : 2 ≤ n) (hi : Function.Injective z) (hu : V z 1 1 ≤ 0.20)
    (i : Fin n) : 0.492 < ‖ratio z 1 i‖ ∧ ‖ratio z 1 i‖ < 1.8 :=
  radius_of_entropy (ratio_pos hi (mem_layers.mpr ⟨by omega, by omega⟩) i)
    ((edge_phi hn hi i).trans hu)

end Erdos1045.Cone
