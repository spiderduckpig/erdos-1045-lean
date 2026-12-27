module

public import Diameter.ConvexDirectionVariance

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Perimeter

variable {n k : ℕ} [NeZero n] {i : Fin n} {q : Fin n → ℂ}
  {b p H U ℓ : ℝ}

private theorem cap_scale (t s w w₂ H U b p : ℝ) (ht : 0 < t) (hp : 0 < p) :
    (t/p) * (H/128) + 1.0004 * (t^2 * (1-s) / (2 * (t/p))) +
    √(2*U*(t^2*capV s (1/t) w w₂ b p)) + capG s (1/t) w b p * U =
    t^2 * capLHS s (1/t) w w₂ H U b p := by
  rw [show 2*U*(t^2*capV s (1/t) w w₂ b p) =
      t^2*(2*U*capV s (1/t) w w₂ b p) by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq ht.le, capLHS]
  field_simp
  ring

theorem capW_one_pos (hk : k ∈ layers n) : 0 < capW n k 1 := by
  obtain ⟨h₁,h₂⟩ := mem_layers.mp hk
  rw [capW, one_mul, one_mul]
  exact div_pos (sin_angle_pos h₁ h₂)
    (mul_pos (by positivity) (sin_angle_pos (by decide) (by omega)))

theorem ArcFrame.angleTest (hq : ArcFrame i k q) (hk : k ∈ layers n)
    (hℓ : 1 ≤ ℓ) (hℓ₁ : ℓ ≤ 1.0004) (hb : 0 < b) (hbπ : b < π/2)
    (hp : 0 < p) (hc : Cap n k H U b p) (ρ : ℝ) :
    AngleTest (dirSample i k (k/(n : ℝ)) b q) U (H/128) ρ ℓ (k*capW n k 1) 0 b := by
  let s := (k : ℝ) / n
  let t := √(k : ℝ)
  let w := capW n k 1
  let w₂ := capW n k 2
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨hk₀,hk₁⟩ := mem_layers.mp hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk₀
  have ht : 0 < t := sqrt_pos.mpr hk'
  have ht₂ : t^2 = k := sq_sqrt hk'.le
  have hs : (n : ℝ) * s = k := mul_div_cancel₀ _ hn.ne'
  have hs₀ : 0 ≤ s := (div_pos hk' hn).le
  have hs₁ : s ≤ 1/2 := by
    have h₂ : 2*(k : ℝ) ≤ n := by exact_mod_cast (show 2*k ≤ n by omega)
    exact (div_le_iff₀ hn).mpr (by linarith only [h₂])
  have hw : 0 < w := capW_one_pos hk
  have hb' : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi hb.le (by linarith only [hbπ,pi_pos])
  have he : capE s (1/t) p = (1-2*s)/(2*(t/p)) := by
    unfold capE
    field_simp
  have hM : 0 ≤ capG s (1/t) w b p :=
    add_nonneg (hs₀.trans (le_max_right _ _)) (by positivity)
  refine ⟨t/p, s*(1-s)/(2*(t/p)) - s*w*sin b, capG s (1/t) w b p,
    dirValue i k s (capE s (1/t) p) b q, by positivity, hM, hq.value_eq b he,
    hq.value_zero (by omega) hs _ _, hq.value_upper hk rfl hs₀ hs₁ hb hbπ hp (by positivity), ?_⟩
  rw [hq.sample_energy (by omega) hs, hq.variance (by omega) hs, sub_zero, zero_mul, add_zero]
  have h₀ : 0 ≤ (k : ℝ) * (1-s) / (2*(t/p)) :=
    div_nonneg (mul_nonneg hk'.le (by linarith only [hs₁])) (by positivity)
  have h₁ := cap_scale t s w w₂ H U b p ht hp
  rw [ht₂] at h₁
  calc
    _ ≤ (t/p) * (H/128) + 1.0004 * (k * (1-s) / (2 * (t/p))) +
        √(2*U*(k*capV s (1/t) w w₂ b p)) + capG s (1/t) w b p * U :=
        add_le_add_left (add_le_add_left (add_le_add_right
          (mul_le_mul_of_nonneg_right hℓ₁ h₀) _) _) _
    _ = _ := h₁
    _ < (k : ℝ) * (w * sin b) := mul_lt_mul_of_pos_left hc hk'
    _ ≤ (k : ℝ) * w * ℓ * sin b := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hℓ) hb'

end Erdos1045.Cone

