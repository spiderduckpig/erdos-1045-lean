module

public import Diameter.ConvexDirectionPhase

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Finset Perimeter Spectral
open scoped ComplexConjugate Fin.CommRing

variable {n k : ℕ} [NeZero n] {i : Fin n} {q : Fin n → ℂ}

/-- First and second moments of the centered reference phases before rotating by b. -/
structure ArcFrame (i : Fin n) (k : ℕ) (q : Fin n → ℂ) : Prop where
  unit : ∀ j, ‖q j‖ = 1
  range : ∀ j ∈ arc i k, ∃ t : ℝ, |t| ≤ angle n k ∧
    (q j).re = cos t ∧ (q j).im = sin t
  total : ∑ j, q j = 0
  square : ∑ j, q j ^ 2 = 0
  inside : ∑ j ∈ arc i k, q j = ((k * capW n k 1 : ℝ) : ℂ)
  squareInside : ∑ j ∈ arc i k, q j ^ 2 = ((k * capW n k 2 : ℝ) : ℂ)

theorem ArcFrame.reflect (h : ArcFrame i k q) : ArcFrame i k (fun j => conj (q j)) := by
  refine ⟨fun j => by rw [Complex.norm_conj, h.unit], ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨t, ht, hr, hi⟩ := h.range j hj
    exact ⟨-t, by rwa [abs_neg], by rw [Complex.conj_re, hr, cos_neg],
      by rw [Complex.conj_im, hi, sin_neg]⟩
  · rw [← map_sum, h.total, map_zero]
  · simp only [← map_pow, ← map_sum, h.square, map_zero]
  · rw [← map_sum, h.inside, Complex.conj_ofReal]
  · simp only [← map_pow, ← map_sum, h.squareInside, Complex.conj_ofReal]

private theorem arcPhase_range (hk : k ∈ layers n) (j : Fin n) (hj : j ∈ arc i k) :
    ∃ t : ℝ, |t| ≤ angle n k ∧ (arcPhase i k j).re = cos t ∧
      (arcPhase i k j).im = sin t := by
  obtain ⟨hk₁, hk₂⟩ := mem_layers.mp hk
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
  have ha' := mem_range.mp ha
  refine ⟨angle n a * 2 - angle n (k-1), ?_, ?_⟩
  · have h₁ : ((k-1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have h₂ : (a : ℝ) ≤ ((k-1 : ℕ) : ℝ) := by exact_mod_cast (show a ≤ k-1 by omega)
    have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
    rw [abs_le]
    unfold angle
    constructor <;> field_simp <;> linarith only [h₁,h₂,Nat.cast_nonneg (α := ℝ) a]
  · rw [arcPhase, add_sub_cancel_left, regular_eq_exp, Fin.val_cast_of_lt (by omega : a < n),
      mul_comm Complex.I, phase, ← Complex.exp_sub,
      show ((2 * π * (a : ℝ) / n : ℝ) : ℂ) * Complex.I -
        ((π * ((k-1 : ℕ) : ℝ)/n : ℝ) : ℂ) * Complex.I =
        ((angle n a * 2 - angle n (k-1) : ℝ) : ℂ) * Complex.I by
          unfold angle; push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact ⟨rfl,rfl⟩

theorem arcPhase_frame (i : Fin n) (hn : 3 ≤ n) (hk : k ∈ layers n) :
    ArcFrame i k (arcPhase i k) := by
  obtain ⟨hk₁,hk₂⟩ := mem_layers.mp hk
  refine ⟨arcPhase_norm i k, arcPhase_range hk, ?_, ?_, ?_, ?_⟩
  · simpa using sum_arcPhase_pow_all i k (by decide : 0 < 1) (by omega)
  · exact sum_arcPhase_pow_all i k (by decide : 0 < 2) (by omega)
  · simpa using sum_arcPhase_pow i hk₁ (by omega) (by decide : 0 < 1) (by omega)
  · simpa using sum_arcPhase_pow i hk₁ (by omega) (by decide : 0 < 2) (by omega)

end Erdos1045.Cone

