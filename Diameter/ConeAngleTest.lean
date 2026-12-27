module

public import Diameter.ConeArc
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Finset
open scoped ComplexConjugate Fin.NatCast

def turn (b : ℝ) : ℂ := ⟨cos b, -sin b⟩

theorem turn_im (b : ℝ) (c : ℂ) :
    (turn b * c).im = ‖c‖ * sin (c.arg - b) := by
  rw [sin_sub, mul_sub, ← mul_assoc, ← mul_assoc, Complex.norm_mul_sin_arg, Complex.norm_mul_cos_arg]
  simp only [Complex.mul_im, turn]
  ring

variable {n : ℕ} [NeZero n] {z w : Fin n → ℂ} {i : Fin n} {k : ℕ}
  {U e ρ ℓ u L b : ℝ}

/-- A certificate computed only from the reference coefficients, the
edge budget and a bound on the mean. -/
def AngleTest (f : Fin n → ℂ) (U e ρ ℓ u L b : ℝ) : Prop :=
  ∃ (α p M : ℝ) (v : Fin n → ℝ),
    0 < α ∧ 0 ≤ M ∧ (∀ j, v j = tangentPrice α (f j) - p) ∧
    ∑ j, v j = 0 ∧ (∀ j, v j ≤ M) ∧
    α * e + ℓ * ((∑ j, ‖f j‖ ^ 2) / (2 * α)) + √(2 * U * ∑ j, (v j) ^ 2) + M * U <
      ((u - L) * ℓ + L * ρ) * sin b

structure EdgeControl (z w : Fin n → ℂ) (U e ρ ℓ : ℝ) : Prop where
  base : ∀ j, displacement w 1 j ≠ 0
  pos : ∀ j, 0 < ‖chord z w 1 j‖
  entropy : ∑ j, phi ‖chord z w 1 j‖ ≤ U
  deviation : ∑ j, (‖chord z w 1 j‖ - (chord z w 1 j).re) ≤ e
  length : ∑ j, ‖chord z w 1 j‖ = (n : ℝ) * ℓ
  mean : ∑ j, chord z w 1 j = (n : ℂ) * ρ

theorem chord_conj (z w : Fin n → ℂ) (k : ℕ) (i : Fin n) :
    chord (fun j => conj (z j)) (fun j => conj (w j)) k i = conj (chord z w k i) := by
  simp only [chord, displacement, map_div₀, map_sub]

theorem EdgeControl.reflect (h : EdgeControl z w U e ρ ℓ) :
    EdgeControl (fun j => conj (z j)) (fun j => conj (w j)) U e ρ ℓ := by
  constructor
  · intro j
    simpa only [displacement, ← map_sub, ne_eq, map_eq_zero] using h.base j
  · simpa only [chord_conj, Complex.norm_conj] using h.pos
  · simpa only [chord_conj, Complex.norm_conj] using h.entropy
  · simpa only [chord_conj, Complex.norm_conj, Complex.conj_re] using h.deviation
  · simpa only [chord_conj, Complex.norm_conj] using h.length
  · simp only [chord_conj, ← map_sum, h.mean, map_mul, map_natCast, Complex.conj_ofReal]

/-- A single test establishes the oriented half-plane inequality. -/
theorem EdgeControl.halfPlane (h : EdgeControl z w U e ρ ℓ)
    (hk : k ≤ n) (hw : displacement w k i ≠ 0) (hu : 0 < u)
    (ht : AngleTest (direction w k i u L (turn b)) U e ρ ℓ u L b) :
    (turn b * chord z w k i).im < 0 := by
  obtain ⟨α,p,M,v,hα,hM,hv,hv0,hvM,hbound⟩ := ht
  have hℓ : ∑ j, ‖chord z w 1 j‖ = Fintype.card (Fin n) * ℓ := by
    rw [Fintype.card_fin, h.length]
  have hs := angular_support hα h.pos h.entropy h.deviation hℓ hv hv0 hvM hM
  rw [← Complex.im_sum, ← Complex.im_sum, direction_chord z i hk u L (turn b) h.base,
    direction_sum w i hk u L (turn b) hw, h.mean] at hs
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [← mul_assoc ((L : ℂ) / n), div_mul_cancel₀ _ hn] at hs
  have ht₁ : (turn b * ((u : ℂ) - L)).im = -(u - L) * sin b := by
    simp [turn]
    ring
  have ht₂ (x : ℂ) : (turn b * ((u : ℂ) * x - (L : ℂ) * ρ)).im =
      u * (turn b * x).im + L * ρ * sin b := by
    simp [turn]
    ring
  rw [ht₁, ht₂] at hs
  exact neg_of_mul_neg_right (by linarith only [hs, hbound] :
    u * (turn b * chord z w k i).im < 0) hu.le

/-- Use L = u for the centered test, or L = 0 for the uncentered one. -/
theorem EdgeControl.angle (h : EdgeControl z w U e ρ ℓ)
    (hk : k ≤ n) (hw : displacement w k i ≠ 0) (hu : 0 < u) (hb : 0 ≤ b)
    (ht : AngleTest (direction w k i u L (turn b)) U e ρ ℓ u L b)
    (ht' : AngleTest (direction (fun j => conj (w j)) k i u L (turn b)) U e ρ ℓ u L b) :
    |(chord z w k i).arg| < b := by
  have hw' : displacement (fun j => conj (w j)) k i ≠ 0 := by
    simpa only [displacement, ← map_sub, ne_eq, map_eq_zero] using hw
  have h₁ := h.halfPlane hk hw hu ht
  have h₂ := h.reflect.halfPlane hk hw' hu ht'
  rw [chord_conj] at h₂
  have hr (x : ℂ) (hx : (turn b * conj x).im < 0) : ‖x‖ * sin (-x.arg - b) < 0 := by
    rw [sin_sub, sin_neg, cos_neg, mul_sub, ← mul_assoc, ← mul_assoc, mul_neg,
      Complex.norm_mul_sin_arg, Complex.norm_mul_cos_arg]
    simp only [Complex.mul_im, turn, Complex.conj_im, Complex.conj_re] at hx
    linarith only [hx]
  rw [turn_im] at h₁
  exact angle_of_sides (Complex.abs_arg_le_pi _) hb
    (neg_of_mul_neg_right h₁ (norm_nonneg _)) (neg_of_mul_neg_right (hr _ h₂) (norm_nonneg _))

end Erdos1045.Cone
