module

public import Diameter.GraphTrig

/-! # Uniform Fourier prices for a closed arc of at most half the sites -/

@[expose] public section

noncomputable section

namespace Erdos1045.Radial

open Real Spectral

variable {n : ℕ} [NeZero n]

def lag (a b : Fin n) : ℝ := 1/2 - (((b-a).val : ℝ)+1) / n

omit [NeZero n] in
theorem lag_angle (a b : Fin n) (j : ℕ) :
    π * j * (((b-a).val : ℝ)+1) / n = π * j * (1/2-lag a b) := by
  rw [lag,sub_sub_cancel,mul_div_assoc]

theorem signs_mass_lower (a b : Fin n) {j : ℕ} (hj : 0 < j) (hjn : j < n) :
    8 * sin (π * j * (1/2-lag a b))^2 / (π * j)^2 ≤ mass (signs a b) j := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hs := mul_pos hn (sine_pos hj hjn)
  have he : (n : ℝ) * sine n j ≤ π * j := by
    rw [sine]
    refine (mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) hn.le).trans_eq ?_
    field_simp
  rw [signs_mass a b hj hjn,lag_angle]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hs.le he 2)

theorem signs_tail (hn : 1 < n) (a b : Fin n) :
    tail (signs a b) ≤ 1 - 4 * lag a b ^ 2 - 8 * cos (π * lag a b)^2 / π^2 := by
  have h := signs_mass_lower a b (by decide : 0 < 1) hn
  rw [Nat.cast_one,mul_one,show π * (1/2-lag a b) = π/2-π*lag a b by ring,
    sin_pi_div_two_sub] at h
  have he : power (signs a b) 0 = 4 * lag a b ^ 2 := by
    rw [signs_mean,lag]
    ring
  rw [tail,he]
  exact sub_le_sub_left h _

theorem signs_second (hn : 2 < n) (a b : Fin n) :
    2 * sin (2 * π * lag a b)^2 / π^2 ≤ mass (signs a b) 2 := by
  have h := signs_mass_lower a b (by decide : 0 < 2) hn
  rw [Nat.cast_ofNat,show π * 2 * (1/2-lag a b) = π-2*π*lag a b by ring,sin_pi_sub] at h
  refine le_trans (le_of_eq ?_) h
  ring

theorem signs_general (hn : 128 ≤ n) (a b : Fin n) (ha : 2*((b-a).val+1) ≤ n) :
    Lx (signs a b) ≤ 0.27 ∧ Ly (signs a b) ≤ 0.36 := by
  have ht : 0 ≤ lag a b := by
    rw [lag,sub_nonneg,div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n) : (0 : ℝ) < n)]
    have ha' : 2 * (((b-a).val : ℝ)+1) ≤ n := by exact_mod_cast ha
    linarith
  obtain ⟨h₁,h₂⟩ := coarse_constants ht (signs_tail (by omega) a b)
    (signs_second (by omega) a b)
  exact ⟨(Lx_coarse hn (abs_signs a b)).trans h₁,(Ly_coarse hn (abs_signs a b)).trans h₂⟩

end Erdos1045.Radial
