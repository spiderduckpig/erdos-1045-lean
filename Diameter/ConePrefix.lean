module

public import Diameter.ConeMass
public import Diameter.Base

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter OddCase

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

def CertifiedPrefix (n : ℕ) [NeZero n] : Prop :=
  ∃ c β p, PriceCap n c ∧ Prices n (n / 4) c β p firstRetained ∧
    Spectrum n (shortWeight n (n / 4) c) (0.28 * n / 2)

theorem deficit_correction (hg : Word.Gauge z) :
    deficit z - deficit z ^ 2 / (2 * (n : ℝ)^2) =
      (n : ℝ) ^ 2 / 2 * (1 - ‖Spectral.hat (cyclic z) 1‖ ^ 2) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [deficit_eq_hat hg]
  unfold cyclic Function.comp
  field_simp
  ring

theorem trial_ratio (hz : Optimal z) :
    logRatio z = Real.log (M n / (n : ℝ)^n) := by
  rw [logRatio, hz.2, Real.log_div (M_pos n).ne' (pow_ne_zero _ (by exact_mod_cast NeZero.ne n))]

private theorem edge_perimeter (hn : 128 ≤ n) (ho : BoundaryOrder z) (hf : Feasible z) :
    (n : ℝ) * Y z 1 1 ≤ 1.235 := by
  have h := edge_eq (by omega : 2 ≤ n) z
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [edgeAngle, angular_eq z (mem_layers.mpr ⟨by omega, by omega⟩), mul_add,
    mul_div_cancel₀ _ hn'] at h
  linarith only [h, perimeter_budget hn ho hf]

variable {m : ℕ} [NeZero m] {x : Fin (2*m) → ℂ}

/-- The prefix estimate with the actual correlation deficit. -/
theorem prefix_of_bridge (hn : 128 ≤ 2*m) (hp : CertifiedPrefix (2*m))
    (ho : BoundaryOrder x) (hf : Feasible x) (hi : Function.Injective x) (hg : Word.Gauge x) :
    logRatio x ≤ 1.235 * 0.64 - 0.66 * V x 1 1 -
      0.052 * (deficit x - deficit x ^ 2 / (2 * ((2*m : ℕ) : ℝ)^2)) := by
  obtain ⟨c,β,p,hc,hpr,hs⟩ := hp
  have he : Even (2*m) := even_two_mul m
  have hb := even_bound (by omega) he hpr hs ho hf hi (reflected_bound (by omega) hf ho)
  rw [deficit_correction hg, logRatio]
  refine hb.trans (sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl)
  have hn' : 0 < ((2*m : ℕ) : ℝ) := by positivity
  have hw : 0 ≤ ∑ j ∈ layers (2*m), shortWeight (2*m) (2*m/4) c j := by
    apply sum_nonneg
    intro j hj
    unfold shortWeight
    split
    · rename_i hj'
      have := hpr.nonneg j (mem_Icc.mpr ⟨(mem_layers.mp hj).1, hj'⟩)
      positivity
    · exact le_rfl
  have ht := mul_le_mul_of_nonneg_left (edge_perimeter hn ho hf) hw
  have hq := short_mass hn he hc
  apply le_of_mul_le_mul_left _ hn'
  linarith only [ht, hq]

theorem basic_bounds (hn : 128 ≤ 2*m) (hp : CertifiedPrefix (2*m))
    (ho : BoundaryOrder x) (hx : Optimal x) (hg : Word.Gauge x)
    (ht : 0.224 ≤ Real.log (M (2*m) / ((2*m : ℕ) : ℝ)^(2*m))) :
    deficit x < 11 ∧ V x 1 1 < 0.87 ∧ edgeAngle x < 12.25 := by
  have h := budget_of_polygon hn hx.1 hx.injective ho hg ((trial_ratio hx).symm ▸ ht)
  exact h.prefix (prefix_of_bridge hn hp ho hx.1 hx.injective hg)

end Erdos1045.Cone
