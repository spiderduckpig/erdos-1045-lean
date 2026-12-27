module

public import Diameter.Defs
public import Diameter.SecantJointDefs
public import Diameter.FiltersSector
import Diameter.BuildAfterStationaryCenterRange

/-!
# Half-period pairing of the linear and constant remainders

Only the remainder is paired. The quadratic price on a displacement
stays at the original unordered pair, even if the bounds used to
certify the opposite pair are different.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant.Joint

open Finset Real

def extra (X Y : ℂ) : ℝ :=
  2 * log ‖1+X‖ + 2 * (Y / (1+X)).re - 2 * Y.re + (X ^ 2).re + 2 * (X * Y).re

private theorem cost {a : ℝ} (ha : 0 < a) (t r E : ℝ) :
    2 * t * r * E ≤ t ^ 2 / a * r ^ 2 + a * E ^ 2 := by
  field_simp
  linarith only [sq_nonneg (t * r - a * E)]

private theorem remainder {x r b ae ao D : ℝ} (hr : 0 ≤ r) (hx : r ≤ x)
    (he : 0 < ae) (ho : 0 < ao) (hb : 0 < b)
    (hd : x^2/2 + (x^2/ae + x^4/ao)/b^2 ≤ D) (E O : ℝ) (hE : 0 ≤ E) (hO : 0 ≤ O) :
    r^4/2 + 2/b * (r^2 * E + x * (r^2 * O)) ≤ D * r^2 + ae * E^2 + ao * O^2 := by
  have hx' := hr.trans hx
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hx 2) (sq_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hr) hE)
    (show 0 ≤ 2/b by positivity)
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hr) hO)
    (show 0 ≤ 2/b * x by positivity)
  have h₄ := cost he (x/b) r E
  have h₅ := cost ho (x^2/b) r O
  have h₆ := mul_le_mul_of_nonneg_right hd (sq_nonneg r)
  rw [div_pow] at h₄ h₅
  rw [add_div] at h₆
  simp only [div_eq_mul_inv] at h₂ h₃ h₄ h₅ h₆ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

variable {x b R sd sh L K c l k ae ao D : ℝ} {X Y E O : ℂ}

theorem extra_pair (hx : ‖X‖ ≤ x) (hs : x < 1)
    (he : 0 < ae) (ho : 0 < ao)
    (hd : x^2/2 + (x^2/ae + x^4/ao)/(1-x^2)^2 ≤ D) (E O : ℂ) :
    (extra X (E + O) + extra (-X) (E - O)) / 2 ≤
      D * ‖X‖ ^ 2 + ae * ‖E‖ ^ 2 + ao * ‖O‖ ^ 2 := by
  have hb : 0 < 1 - x^2 := by nlinarith only [hs,(norm_nonneg _).trans hx]
  have h := remainder (norm_nonneg X) hx he ho hb hd ‖E‖ ‖O‖ (norm_nonneg _) (norm_nonneg _)
  have h₁ := Frozen.paired_log (hx.trans_lt hs)
  have h₂ := Frozen.paired_linear hx hs E O
  simp only [extra, ← sub_eq_add_neg, neg_sq, neg_mul, Complex.neg_re, mul_add, mul_sub,
    Complex.add_re, Complex.sub_re]
  linarith only [h,h₁,h₂]

theorem pair_bound (p : Filters.DiskPrice b R x sd sh L K c l k)
    (hx : ‖X‖ ≤ x) (hn : 1 + X + Y ≠ 0)
    (hw : ‖1 + X + Y‖ ≤ R) (ha : |(1 + X + Y).arg| ≤ b) (hy : Y = E + O)
    (he : 0 < ae) (ho : 0 < ao)
    (hd : x^2/2 + (x^2/ae + x^4/ao)/(1-x^2)^2 ≤ D) :
    2 * log ‖1 + X + Y‖ ≤ pair l k D ae ao X Y E O + 2 * Y.re +
      (extra X Y - extra (-X) (E - O)) / 2 := by
  have h := extra_pair hx p.small he ho hd E O
  rw [← hy] at h
  have hc := p.chord hx hn hw ha
  unfold pair
  unfold extra at h ⊢
  linarith only [h,hc]

variable {n m : ℕ} [NeZero n] [NeZero m]

omit [NeZero n] in
private theorem twice (f : Fin n → Fin n → ℝ) (hd : ∀ i, f i i = 0)
    (hs : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j ∈ Iio i, f i j := by
  have h (i : Fin n) : ∑ j, f i j = (∑ j ∈ Ioi i, f i j) + ∑ j ∈ Iio i, f i j := by
    have he : univ.erase i = Ioi i ∪ Iio i := by
      ext j
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_Ioi, mem_Iio]
      exact ne_iff_lt_or_gt.trans or_comm
    rw [← add_sum_erase univ (f i) (mem_univ i), hd, zero_add, he, sum_union (disjoint_Ioi_Iio _)]
  have h' : (∑ i, ∑ j ∈ Ioi i, f i j) = ∑ i, ∑ j ∈ Iio i, f i j := by
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun i ↦ ⟨i.2, i.1⟩) (fun i ↦ ⟨i.2, i.1⟩) ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
    · exact fun i _ ↦ hs _ _
  simp_rw [h, sum_add_distrib, h', two_mul]

theorem ratio_symm (v : Fin n → ℂ) (i j : Fin n) : ratio v i j = ratio v j i := by
  rw [ratio, ratio, ← neg_sub (v j), ← neg_sub (grid j), neg_div_neg_eq]

theorem balance (x y : Fin n → ℂ) (a : Fin n) :
    ∑ i, ∑ j ∈ Iio i, (extra (ratio x i j) (ratio y i j) -
      extra (ratio x (i+a) (j+a)) (ratio y (i+a) (j+a))) / 2 = 0 := by
  let f (i j : Fin n) := extra (ratio x i j) (ratio y i j)
  have hd (i : Fin n) : f i i = 0 := by simp [f, extra, ratio]
  have hs (i j : Fin n) : f i j = f j i := by
    dsimp only [f]
    rw [ratio_symm x i j, ratio_symm y i j]
  have he : (∑ i, ∑ j, f (i+a) (j+a)) = ∑ i, ∑ j, f i j := by
    rw [← Equiv.sum_comp (Equiv.addRight a) (fun i ↦ ∑ j, f i j)]
    exact sum_congr rfl fun i _ ↦ Equiv.sum_comp (Equiv.addRight a) (f (i+a))
  rw [twice (fun i j ↦ f (i+a) (j+a)) (fun _ ↦ hd _) (fun _ _ ↦ hs _ _), twice f hd hs] at he
  change ∑ i, ∑ j ∈ Iio i, (f i j - f (i+a) (j+a)) / 2 = 0
  simp only [← sum_div, sum_sub_distrib]
  exact div_eq_zero_iff.mpr (Or.inl (sub_eq_zero.mpr (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he).symm))

end Erdos1045.Secant.Joint
