module

public import Diameter.Defs
public import Diameter.Tail

/-!
# First mode of almost balanced sign words

A shift by the most frequent run length reverses the sign of a balanced
word with at most two exceptions.  This avoids a trigonometric expansion
of the squared mode at a balanced triple.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

variable {ι : Type*} [Fintype ι] {h A : ℝ} {u : ι → ℂ}

/-- A Fourier coefficient of a sign word with amplitude `A` and phase factors `u`. -/
def mode (h A : ℝ) (u : ι → ℂ) (s : ι → Bool) : ℂ :=
  (h : ℂ) * ∑ i, u i * (if s i then (A : ℂ) else -(A : ℂ))

theorem mode_flip (s : ι → Bool) :
    mode h A u (fun i => !(s i)) = -mode h A u s := by
  unfold mode
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases hi : s i <;> simp [hi]

theorem mode_change (hh : 0 ≤ h) (hA : 0 ≤ A) (hu : ∀ i, ‖u i‖ = 1)
    (s t : ι → Bool) :
    ‖mode h A u s - mode h A u t‖ ≤ h * (changes s t : ℝ) * (2 * A) := by
  let D := Finset.univ.filter (fun i => s i ≠ t i)
  let F (s : ι → Bool) (i : ι) := u i * (if s i then (A : ℂ) else -(A : ℂ))
  have hn (a : ι → Bool) (i : ι) : ‖F a i‖ = A := by
    unfold F
    rw [norm_mul, hu, one_mul]
    split
    · exact Complex.norm_of_nonneg hA
    · rw [norm_neg, Complex.norm_of_nonneg hA]
  have he : (∑ i, (F s i - F t i)) = ∑ i ∈ D, (F s i - F t i) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hd
    have hi' : s i = t i := by
      by_contra hne
      exact hd (Finset.mem_filter.mpr ⟨hi, hne⟩)
    simp [F, hi']
  change ‖(h : ℂ) * (∑ i, F s i) - (h : ℂ) * (∑ i, F t i)‖ ≤ _
  rw [← mul_sub, ← Finset.sum_sub_distrib, he, norm_mul, Complex.norm_of_nonneg hh,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hh
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ i ∈ D, ‖F s i - F t i‖ ≤ ∑ _i ∈ D, 2 * A := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [hn, two_mul] using norm_sub_le (F s i) (F t i)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; rfl

theorem mode_permute (s : ι → Bool) (e : ι ≃ ι) {ζ : ℂ}
    (he : ∀ i, u (e i) = ζ * u i) :
    ζ * mode h A u (fun i => s (e i)) = mode h A u s := by
  unfold mode
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  rw [he, mul_assoc]

theorem mode_anti_shift (hh : 0 ≤ h) (ha : 0 ≤ A) (hA : A ≤ 1.571)
    (hu : ∀ i, ‖u i‖ = 1) (s : ι → Bool) (e : ι ≃ ι) {ζ : ℂ}
    (he : ∀ i, u (e i) = ζ * u i) (hz : ‖ζ‖ = 1) (hr : 0 ≤ ζ.re)
    (hcount : changes (fun i => s (e i)) (fun i => !(s i)) ≤ 2) :
    ‖mode h A u s‖ ≤ 6 * h := by
  have hsq : 2 ≤ ‖1 + ζ‖ ^ 2 := by
    have hnorm := Complex.sq_norm_sub_sq_re ζ
    rw [hz] at hnorm
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
      Complex.add_im, Complex.one_im]
    linarith only [hnorm, hr]
  have hcoef : 1.4 ≤ ‖1 + ζ‖ := by
    nlinarith only [hsq, norm_nonneg (1 + ζ)]
  have h₁ : (1 + ζ) * mode h A u s =
      ζ * (mode h A u (fun i => s (e i)) - mode h A u (fun i => !(s i))) := by
    rw [mul_sub, mode_permute s e he, mode_flip]
    ring
  have h₂ := mode_change hh ha hu (fun i => s (e i)) (fun i => !(s i))
  have h₃ : (changes (fun i => s (e i)) (fun i => !(s i)) : ℝ) ≤ 2 := by
    exact_mod_cast hcount
  have h₄ : 1.4 * ‖mode h A u s‖ ≤ h * 2 * (2 * A) := by
    calc
      _ ≤ ‖1 + ζ‖ * ‖mode h A u s‖ :=
        mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ = ‖mode h A u (fun i => s (e i)) - mode h A u (fun i => !(s i))‖ := by
        rw [← norm_mul, h₁, norm_mul, hz, one_mul]
      _ ≤ _ := h₂.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₃ hh) (by positivity))
  linarith only [h₄, mul_le_mul_of_nonneg_left hA hh, hh]

/-- The first-harmonic control used in the last neighborhood also tolerates
a normalized (L^2) perturbation of the sign field. -/
theorem harmonic_bound {E R : ℝ}
    (hh : 0 ≤ h) (hh' : h ≤ 0.0001) (ha : 0 ≤ A) (hA : A ≤ 1.571)
    (hu : ∀ i, ‖u i‖ = 1) (s t : ι → Bool)
    (hc : changes s t ≤ 88) (ht : ‖mode h A u t‖ ≤ 6 * h)
    (hR : R ≤ 22 * h) (hE : E ≤ 0.04 * R + 6 * h ^ 2) :
    2 * ‖mode h A u s‖ + 2 * E ≤ 0.061 := by
  have hnear := mode_change hh ha hu s t
  have hc' : (changes s t : ℝ) ≤ 88 := by exact_mod_cast hc
  have hmode : ‖mode h A u s - mode h A u t‖ ≤ h * 88 * (2 * A) :=
    hnear.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc' hh) (by positivity))
  have hdiff := norm_sub_norm_le (mode h A u s) (mode h A u t)
  linarith only [hdiff, ht, hmode, hE, hR, hh', mul_le_mul_of_nonneg_left hA hh,
    mul_le_mul_of_nonneg_left hh' hh]

end Erdos1045.Tail
