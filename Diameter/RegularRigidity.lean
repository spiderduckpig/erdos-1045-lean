module

public import Diameter.Defs
public import Diameter.Regular
public import Mathlib.Tactic.LinearCombination

/-!
# Rigidity of a regular distance matrix

Normalizing two marked sites to zero and one recovers the real coordinates.
The remaining distance equations recover the imaginary coordinates up to a
single common sign. For a regular polygon this sign is absorbed by reversal
of the labelling.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

open scoped ComplexConjugate

variable {ι : Type*} {n : ℕ}

private theorem normalized_coordinates {z w : ι → ℂ}
    (hd : ∀ i j, ‖z i - z j‖ = ‖w i - w j‖)
    (h0 : ∀ i, ‖z i‖ = ‖w i‖) (h1 : ∀ i, ‖z i - 1‖ = ‖w i - 1‖) :
    (∀ i, z i = w i) ∨ (∀ i, z i = conj (w i)) := by
  have hs (i : ι) : (z i).re * (z i).re + (z i).im * (z i).im =
      (w i).re * (w i).re + (w i).im * (w i).im := by
    have h := congrArg (fun x : ℝ => x ^ 2) (h0 i)
    simp only [Complex.sq_norm, Complex.normSq_apply] at h
    exact h
  have hr (i : ι) : (z i).re = (w i).re := by
    have h := congrArg (fun x : ℝ => x ^ 2) (h1 i)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero] at h
    linarith only [hs i, h]
  have hi (i j : ι) : (z i).im * (z j).im = (w i).im * (w j).im := by
    have h := congrArg (fun x : ℝ => x ^ 2) (hd i j)
    have hi := hs i
    have hj := hs j
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      hr] at h hi hj
    linarith only [hi, hj, h]
  by_cases he : ∀ i, (z i).im = (w i).im
  · exact Or.inl fun i => Complex.ext (hr i) (he i)
  obtain ⟨k, hk⟩ := not_forall.mp he
  have hk' := (mul_self_eq_mul_self_iff.mp (hi k k)).resolve_left hk
  have hn : (w k).im ≠ 0 := by
    intro h
    apply hk
    rw [hk', h, neg_zero]
  right
  intro i
  refine Complex.ext (hr i) ?_
  rw [Complex.conj_im]
  apply mul_left_cancel₀ hn
  have h := hi k i
  rw [hk'] at h
  linarith only [h]

private theorem coordinates_restore {z w : ι → ℂ} {a b : ι}
    (hab : w b ≠ w a) (he : ‖z b - z a‖ = ‖w b - w a‖)
    (h : ∀ i, (z i - z a) / (z b - z a) = (w i - w a) / (w b - w a)) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ∀ i, z i = u * w i + v := by
  have hw := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab)
  have hz := norm_ne_zero_iff.mp (he.trans_ne hw)
  let u := (z b - z a) / (w b - w a)
  refine ⟨u, z a - u * w a, ?_, ?_⟩
  · unfold u
    rw [norm_div, he, div_self hw]
  · intro i
    have h' : z i - z a = u * (w i - w a) := by
      rw [(div_eq_iff hz).mp (h i)]
      unfold u
      ring
    linear_combination h'

/-- Two labelled configurations in the plane with equal distance matrices
and at least two distinct sites differ by one Euclidean isometry. -/
theorem rigid_of_norm_sub_eq {z w : ι → ℂ} {a b : ι} (hab : w b ≠ w a)
    (hd : ∀ i j, ‖z i - z j‖ = ‖w i - w j‖) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ((∀ i, z i = u * w i + v) ∨
      (∀ i, z i = u * conj (w i) + v)) := by
  let Z (i : ι) := (z i - z a) / (z b - z a)
  let W (i : ι) := (w i - w a) / (w b - w a)
  have h (i j : ι) : ‖Z i - Z j‖ = ‖W i - W j‖ := by
    simp only [Z, W, ← sub_div, sub_sub_sub_cancel_right, norm_div, hd]
  have h0 (i : ι) : ‖Z i‖ = ‖W i‖ := by simp only [Z, W, norm_div, hd]
  have hw : w b - w a ≠ 0 := sub_ne_zero.mpr hab
  have hz : z b - z a ≠ 0 :=
    norm_ne_zero_iff.mp ((hd b a).trans_ne (norm_ne_zero_iff.mpr hw))
  have h1 (i : ι) : ‖Z i - 1‖ = ‖W i - 1‖ := by
    simpa only [Z, W, div_self hw, div_self hz] using h i b
  rcases normalized_coordinates h h0 h1 with he | he
  · obtain ⟨u, v, hu, huv⟩ := coordinates_restore hab (hd b a) he
    exact ⟨u, v, hu, Or.inl huv⟩
  · have hw' : conj (w b) ≠ conj (w a) := (starRingEnd ℂ).injective.ne hab
    have hc : ‖z b - z a‖ = ‖conj (w b) - conj (w a)‖ := by
      rw [← map_sub, Complex.norm_conj, hd]
    have he' (i : ι) :
        Z i = (conj (w i) - conj (w a)) / (conj (w b) - conj (w a)) := by
      rw [he i]
      unfold W
      rw [map_div₀, map_sub, map_sub]
    obtain ⟨u, v, hu, huv⟩ := coordinates_restore (w := fun i => conj (w i))
      (a := a) (b := b) hw' hc he'
    exact ⟨u, v, hu, Or.inr huv⟩

theorem conj_regular [NeZero n] (i : Fin n) : conj (regular n i) = regular n (-i) := by
  apply mul_right_cancel₀ (show regular n i ≠ 0 by
    rw [← norm_ne_zero_iff, norm_regular]
    exact one_ne_zero)
  rw [Complex.conj_mul', norm_regular, ← regular_add, neg_add_cancel, regular_zero]
  norm_num

theorem conj_oddRegular [NeZero n] (i : Fin n) :
    conj (oddRegular n i) = oddRegular n (-i) := by
  rw [oddRegular, map_mul, Complex.conj_ofReal, conj_regular, oddRegular]

/-- Reflection of a regular polygon is equivalent to reversing its labels. -/
theorem oddRegular_rigid (hn : 3 ≤ n) {z : Fin n → ℂ}
    (hd : ∀ i j, ‖z i - z j‖ = ‖oddRegular n i - oddRegular n j‖) :
    ∃ (u v : ℂ) (σ : Equiv.Perm (Fin n)), ‖u‖ = 1 ∧
      ∀ i, z i = u * oddRegular n (σ i) + v := by
  let : NeZero n := ⟨by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hb : b ≠ 0 := by
    intro h
    have h' := congrArg Fin.val h
    simp [b] at h'
  obtain ⟨u, v, hu, he | he⟩ :=
    rigid_of_norm_sub_eq ((oddRegular_injective hn).ne hb) hd
  · exact ⟨u, v, Equiv.refl _, hu, he⟩
  · refine ⟨u, v, Equiv.neg _, hu, fun i => ?_⟩
    rw [he, conj_oddRegular]
    rfl

end Erdos1045
