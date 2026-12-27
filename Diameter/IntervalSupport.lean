module

public import Diameter.Defs
public import Diameter.ConeAngleTest
public import Diameter.IntervalComplex
public import Diameter.IntervalFinite
import Diameter.BuildAfterFourierTicks

@[expose] public section

noncomputable section

namespace Erdos1045.GridAngle

open Real Cone Finset
open scoped ComplexConjugate

/-- Exact support of a disk after charging the angular loss. -/
def price (α : ℝ) (f : ℂ) : ℝ := ‖f + (α : ℂ) * Complex.I‖ - α

theorem charge (α : ℝ) (f c : ℂ) :
    (f * c).im ≤ α * (‖c‖ - c.re) + price α f * ‖c‖ := by
  have h := Complex.im_le_norm ((f + (α : ℂ) * Complex.I) * c)
  rw [norm_mul, add_mul, Complex.add_im, Complex.mul_im ((α : ℂ) * Complex.I),
    Complex.mul_re, Complex.mul_im (α : ℂ), Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im] at h
  unfold price
  linarith only [h]

variable {ι : Type*} [Fintype ι] {α e U : ℝ}

theorem charge_sum {c f : ι → ℂ} {p : ι → ℝ} {M : ℝ}
    (ha : 0 ≤ α) (hm : 0 ≤ M) (hp : ∀ j, price α (f j) ≤ p j)
    (hM : ∀ j, p j ≤ M) (hc : ∀ j, 0 < ‖c j‖)
    (he : ∑ j, (‖c j‖ - (c j).re) ≤ e)
    (hu : ∑ j, phi ‖c j‖ ≤ U) :
    (∑ j, f j * c j).im ≤ α * e + (∑ j, p j) + √(2 * U * ∑ j, (p j)^2) + M * U := by
  have hv := entropy_support hc hu hM hm
  simp only [mul_sub, mul_one, sum_sub_distrib] at hv
  have h := sum_le_sum (s := univ) fun j _ ↦ (charge α (f j) (c j)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hp j) (norm_nonneg _)))
  rw [sum_add_distrib, ← mul_sum, ← Complex.im_sum] at h
  linarith only [h, hv, mul_le_mul_of_nonneg_left he ha]

variable {n k : ℕ} [NeZero n] {i : Fin n} {z w : Fin n → ℂ}
  {ρ ℓ b E V R : ℝ}

/-- Upper bounds on the exact support prices and their entropy correction. -/
def Support (f : Fin n → ℂ) (α E V R b : ℝ) : Prop :=
  ∃ (p : Fin n → ℝ) (M : ℝ), 0 ≤ α ∧ 0 ≤ M ∧
    (∀ j, price α (f j) ≤ p j) ∧ (∀ j, p j ≤ M) ∧
    α * E + (∑ j, p j) + √(2 * V * ∑ j, (p j)^2) + M * V < R * sin b

omit [NeZero n] in
theorem Support.reindex {f g : Fin n → ℂ} (h : Support f α E V R b)
    (σ : Equiv.Perm (Fin n)) (he : ∀ j, g (σ j) = f j) : Support g α E V R b := by
  obtain ⟨p, M, ha, hm, hp, hM, ht⟩ := h
  refine ⟨fun j ↦ p (σ.symm j), M, ha, hm, ?_, fun j ↦ hM _, ?_⟩
  · intro j
    have h := hp (σ.symm j)
    rw [← he, σ.apply_symm_apply] at h
    exact h
  · rw [Equiv.sum_comp σ.symm p, Equiv.sum_comp σ.symm (fun j ↦ (p j)^2)]
    exact ht

theorem support_side (h : EdgeControl z w U e ρ ℓ)
    (hk : k ≤ n) (he : e ≤ E) (hv : U ≤ V)
    (hr : R ≤ ρ) (hs : 0 ≤ sin b)
    (ht : Support (direction w k i 1 1 (turn b)) α E V R b) :
    (turn b * chord z w k i).im < 0 := by
  obtain ⟨p, M, ha, hm, hp, hM, hh⟩ := ht
  have h₁ := charge_sum ha hm hp hM h.pos (h.deviation.trans he) (h.entropy.trans hv)
  have h₂ := (h₁.trans_lt hh).trans_le (mul_le_mul_of_nonneg_right hr hs)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [direction_chord z i hk 1 1 (turn b) h.base, h.mean, Complex.ofReal_one, one_mul,
    ← mul_assoc ((1 : ℂ) / n), div_mul_cancel₀ _ hn, one_mul, mul_sub,
    Complex.sub_im, Complex.mul_im (turn b) ↑ρ, Complex.ofReal_re, Complex.ofReal_im] at h₂
  change (turn b * chord z w k i).im - ((turn b).re * 0 + -sin b * ρ) < ρ * sin b at h₂
  linarith only [h₂]

theorem support_angle (h : EdgeControl z w U e ρ ℓ) (hk : k ≤ n)
    (he : e ≤ E) (hv : U ≤ V)
    (hr : R ≤ ρ) (hb : 0 ≤ b) (hs : 0 ≤ sin b)
    (ht : Support (direction w k i 1 1 (turn b)) α E V R b)
    (ht' : Support (direction (fun j ↦ conj (w j)) k i 1 1 (turn b)) α E V R b) :
    |(chord z w k i).arg| ≤ b := by
  have h₁ := support_side h hk he hv hr hs ht
  have h₂ := support_side h.reflect hk he hv hr hs ht'
  rw [chord_conj] at h₂
  have hc (c : ℂ) (hx : (turn b * conj c).im < 0) :
      ‖c‖ * sin (-c.arg - b) < 0 := by
    rw [sin_sub, sin_neg, cos_neg, mul_sub, ← mul_assoc, ← mul_assoc, mul_neg,
      Complex.norm_mul_sin_arg, Complex.norm_mul_cos_arg]
    simp only [Complex.mul_im, turn, Complex.conj_im, Complex.conj_re] at hx
    linarith only [hx]
  rw [turn_im] at h₁
  exact (angle_of_sides (Complex.abs_arg_le_pi _) hb
    (neg_of_mul_neg_right h₁ (norm_nonneg _)) (neg_of_mul_neg_right (hc _ h₂) (norm_nonneg _))).le

end Erdos1045.GridAngle
