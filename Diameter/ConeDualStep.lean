module

public import Diameter.ConeDualLayers
public import Diameter.ConeDualSums

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.Dual

open Finset Real Perimeter

variable {m : ℕ} [NeZero m] {z : Fin (2*m) → ℂ} {w : DualInput}
  {D₀ μ B C₁ C₂ target : ℝ} {priorU : ℕ} {M : ℕ → ℝ} {ang : ℕ → ℕ} {b : Bool}

set_option maxHeartbeats 800000 in
/-- All signed layer coefficients are eliminated by the covariance tests.
The remaining two nonnegative prices multiply the deficit and the constant mode. -/
theorem Verified.bound (hc : Verified (2*m) w D₀ μ B C₁ C₂ target priorU M ang b)
    (hn : 16 ≤ 2*m) (ho : BoundaryOrder z) (hf : Feasible z) (hi : Function.Injective z)
    (hg : Word.Gauge z) (hd : deficit z ≤ D₀) (hμ : μ ≤ logRatio z)
    (hs : 0 ≤ ((2*m:ℕ):ℝ)/2 * ∑ k ∈ layers (2*m), w.real.layerTerm z M b k)
    (hb : ∀ s : Fin (2*m) → Bool, Word.Anti s → Box.score s ≤ B) :
    (if b then V z 1 1 else deficit z) ≤ target := by
  have hw := hc.legal.real
  have h₀ := deficit_nonneg hf
  have he : Even (2*m) := even_two_mul m
  have h₁ := layer_bound hn he ho hi hf hw hμ hc.prices hs
  have h₂ := signed_bound (by omega) hg hc.matrix
  have h₃ := radial_sum (by omega) he hf h₀ hd hw
  have h₄ := boxes_le hw hd (by omega) hf hb hc.c₁ hc.c₂ hc.first hc.second
  have h₅ := mul_le_mul_of_nonneg_left (mean_le h₀ hd) hw.mean
  have h₆ := mul_le_mul_of_nonneg_left (reflection_le (by omega) ho hf hg) hw.proj
  obtain ⟨hp,hq,ht⟩ := hc.total
  have h₇ := mul_nonneg hp (div_nonneg h₀ zero_le_two)
  have h₈ := mul_nonneg hq (constant_nonneg z)
  have htarget : (if b then V z 1 1 else deficit z) =
      (if b then V z 1 1 else 0) + (if b then 0 else 2) * (deficit z / 2) := by
    cases b <;> simp
    ring
  apply le_trans _ ht
  rw [htarget, Dual.total]
  unfold d at h₇
  unfold zeta at h₈
  rw [mul_div_assoc w.real.mean D₀] at h₇
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

/-- One certified step of the alignment and entropy induction. -/
theorem step (z : Fin (2*m) → ℂ) : Step m z := by
  intro w D₀ μ B C₁ C₂ target priorU M ang b hn ho hz hg hd hu hμ ha hc hb
  exact hc.bound hn ho hz.1 hz.injective hg hd hμ (hc.layers_nonneg hz.1 hz.injective hu ha) hb

end Erdos1045.Cone.Dual
