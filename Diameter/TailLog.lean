module

public import Diameter.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterFrozenCompare

/-!
# Paired logarithms and the sharp remainder estimate

The half-turn acts by `(x,u) ↦ (x,-u)` on the relative chord
displacements of the angular and center fields. The exact pairing
eliminates all odd powers of the center displacement.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

/-- Cubic and quartic prices for angular radius `b` and center radius `r`. -/
structure Prices (b r k l : ℝ) : Prop where
  b1 : b < 1
  small : r ^ 2 < (1 - b) ^ 2
  k0 : 0 ≤ k
  l0 : 0 ≤ l
  cubic : 2 + b ≤ k * (1 - b) ^ 2
  quartic : 1 ≤ 2 * l * (1 - b) ^ 2 * ((1 - b) ^ 2 - r ^ 2)

theorem prices_zero : Prices 0 0.018 2 0.51 := by constructor <;> norm_num
theorem prices_second : Prices 0.112 0.112 2.70 0.84 := by constructor <;> norm_num
theorem prices_third : Prices 0.009 0.009 2.06 0.53 := by constructor <;> norm_num
theorem prices_final : Prices 0.003 0.003 2.03 0.51 := by constructor <;> norm_num

/-- Remainder beyond the pure angular term and the quadratic center term. -/
def remainder (u x : ℂ) : ℝ :=
  Real.log ‖1 - u ^ 2 / (1 + x) ^ 2‖ + (u ^ 2).re

variable {b r k l : ℝ} {u x : ℂ}

theorem one_add_lower (hx : ‖x‖ ≤ b) : 1 - b ≤ ‖1 + x‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (-x)
  rw [norm_one, norm_neg, sub_neg_eq_add] at h
  linarith

theorem log_error {z : ℂ} (hz : ‖z‖ < 1) :
    |Real.log ‖1 - z‖ + z.re| ≤ ‖z‖ ^ 2 / (2 * (1 - ‖z‖)) := by
  have h := Complex.norm_log_one_add_sub_self_le (z := -z) (by rwa [norm_neg])
  have h' := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, Complex.neg_re, sub_neg_eq_add, Complex.log_re,
    norm_neg, ← sub_eq_add_neg] at h'
  exact h'.trans_eq (by have hp := sub_pos.mpr hz; field_simp)

theorem Prices.quartic_error (p : Prices b r k l) (hu : ‖u‖ ≤ r) (hx : ‖x‖ ≤ b) :
    |Real.log ‖1 - u ^ 2 / (1 + x) ^ 2‖ + (u ^ 2 / (1 + x) ^ 2).re| ≤
    l * (‖u‖ ^ 2) ^ 2 := by
  let D := (1 - b) ^ 2
  let y := u ^ 2 / (1 + x) ^ 2
  have hD : r ^ 2 < D := p.small
  have hd : 0 < D := lt_of_le_of_lt (sq_nonneg _) hD
  have den : D ≤ ‖1 + x‖ ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr p.b1.le) (one_add_lower hx) 2
  have hy : ‖y‖ ≤ ‖u‖ ^ 2 / D := by
    unfold y
    rw [norm_div, norm_pow, norm_pow]
    exact div_le_div₀ (sq_nonneg _) le_rfl hd den
  have hr := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg u) hu 2) hd.le
  have hy' := hy.trans hr
  have hc : 0 < 1 - r ^ 2 / D := sub_pos.mpr ((div_lt_one hd).mpr hD)
  have ht : ‖y‖ < 1 := by linarith only [hy', hc]
  change |Real.log ‖1 - y‖ + y.re| ≤ _
  refine (log_error ht).trans ?_
  calc
    _ ≤ (‖u‖ ^ 2 / D) ^ 2 / (2 * (1 - r ^ 2 / D)) :=
      div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hy 2)
        (by positivity) (by linarith only [hy'])
    _ = (‖u‖ ^ 2) ^ 2 / (2 * D * (D - r ^ 2)) := by
      have hs := sub_pos.mpr hD
      have he : 1 - r ^ 2 / D = (D - r ^ 2) / D := by field_simp
      rw [he]
      field_simp
    _ ≤ _ := by
      have hs := sub_pos.mpr hD
      rw [div_le_iff₀ (by positivity)]
      have hl : 1 ≤ 2 * l * D * (D - r ^ 2) := p.quartic
      linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (‖u‖ ^ 2))]

theorem Prices.cubic_error (p : Prices b r k l) (u : ℂ) (hx : ‖x‖ ≤ b) :
    ‖u ^ 2 - u ^ 2 / (1 + x) ^ 2‖ ≤ k * ‖u‖ ^ 2 * ‖x‖ := by
  have hp := sub_pos.mpr p.b1
  have hp' := lt_of_lt_of_le hp (one_add_lower hx)
  have hn := norm_pos_iff.mp hp'
  have hid : u ^ 2 - u ^ 2 / (1 + x) ^ 2 =
      u ^ 2 * x * (2 + x) / (1 + x) ^ 2 := by field_simp; ring
  rw [hid, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, div_le_iff₀ (by positivity)]
  have ht : ‖2 + x‖ ≤ 2 + b :=
    (norm_add_le _ _).trans (by rw [Complex.norm_two]; exact add_le_add le_rfl hx)
  have hk : 2 + b ≤ k * ‖1 + x‖ ^ 2 :=
    p.cubic.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le (one_add_lower hx) 2) p.k0)
  linarith only [mul_le_mul_of_nonneg_left (ht.trans hk)
    (by positivity : 0 ≤ ‖u‖ ^ 2 * ‖x‖)]

theorem Prices.pointwise (p : Prices b r k l) (hu : ‖u‖ ≤ r) (hx : ‖x‖ ≤ b) :
    |remainder u x| ≤ k * ‖u‖ ^ 2 * ‖x‖ + l * (‖u‖ ^ 2) ^ 2 := by
  have hc := (Complex.abs_re_le_norm _).trans (p.cubic_error u hx)
  rw [Complex.sub_re] at hc
  have hq := p.quartic_error hu hx
  unfold remainder
  rw [abs_le] at hc hq ⊢
  constructor <;> linarith

theorem Prices.paired (p : Prices b r k l) (hu : ‖u‖ ≤ r) (hx : ‖x‖ ≤ b) :
    Real.log ‖1 + x + u‖ + Real.log ‖1 + x - u‖ =
      2 * Real.log ‖1 + x‖ - (u ^ 2).re + remainder u x := by
  have hd := sub_pos.mpr p.b1
  have hc := one_add_lower hx
  have ht : ‖u‖ < ‖1 + x‖ := by
    have hs := (pow_le_pow_left₀ (norm_nonneg u) hu 2).trans_lt p.small
    nlinarith only [hd, hc, hs]
  have hp : 0 < ‖1 + x + u‖ := by
    have h := norm_sub_norm_le (1 + x) (-u)
    rw [norm_neg, sub_neg_eq_add] at h
    exact lt_of_lt_of_le (sub_pos.mpr ht) h
  have hm : 0 < ‖1 + x - u‖ := (sub_pos.mpr ht).trans_le (norm_sub_norm_le _ _)
  have hn := norm_pos_iff.mp (hd.trans_le hc)
  have hid : (1 + x + u) * (1 + x - u) =
      (1 + x) ^ 2 * (1 - u ^ 2 / (1 + x) ^ 2) := by field_simp; ring
  have hy : 1 - u ^ 2 / (1 + x) ^ 2 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hid
    exact mul_ne_zero (norm_pos_iff.mp hp) (norm_pos_iff.mp hm) hid
  unfold remainder
  rw [← Real.log_mul hp.ne' hm.ne', ← norm_mul, hid, norm_mul, norm_pow,
    Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)) (norm_ne_zero_iff.mpr hy),
    Real.log_pow]
  push_cast
  ring

variable {ι : Type*} [Fintype ι]

/-- Exact paired-log decomposition under any permutation with the half-turn parities. -/
theorem Prices.decompose (p : Prices b r k l) (u x : ι → ℂ)
    (hu : ∀ i, ‖u i‖ ≤ r) (hx : ∀ i, ‖x i‖ ≤ b)
    (e : ι ≃ ι) (he : ∀ i, u (e i) = -u i) (he' : ∀ i, x (e i) = x i) :
    (∑ i, 2 * Real.log ‖1 + x i + u i‖) =
      (∑ i, 2 * Real.log ‖1 + x i‖) - (∑ i, ((u i) ^ 2).re) +
      ∑ i, remainder (u i) (x i) := by
  have hperm : (∑ i, Real.log ‖1 + x i - u i‖) = ∑ i, Real.log ‖1 + x i + u i‖ := by
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [he', he, sub_eq_add_neg]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => p.paired (hu i) (hx i))
  rw [Finset.sum_add_distrib, hperm, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
  rw [← Finset.mul_sum, two_mul]
  exact hs

/-- Cauchy-Schwarz summed remainder in terms of the norm of the squared center field. -/
theorem Prices.sum_error (p : Prices b r k l) (u x : ι → ℂ)
    (hu : ∀ i, ‖u i‖ ≤ r) (hx : ∀ i, ‖x i‖ ≤ b)
    {U X : ℝ} (hU : 0 ≤ U) (hX : 0 ≤ X)
    (hU' : (∑ i, (‖u i‖ ^ 2) ^ 2) ≤ U ^ 2)
    (hX' : (∑ i, ‖x i‖ ^ 2) ≤ X ^ 2) :
    |∑ i, remainder (u i) (x i)| ≤ k * U * X + l * U ^ 2 := by
  have hcs : (∑ i, ‖u i‖ ^ 2 * ‖x i‖) ≤ U * X := by
    apply le_of_sq_le_sq _ (mul_nonneg hU hX)
    rw [mul_pow]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖ ^ 2)
      (fun i => ‖x i‖)).trans (mul_le_mul hU' hX' (by positivity) (sq_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => p.pointwise (hu i) (hx i))
  refine hb.trans ?_
  simp_rw [mul_assoc k, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hcs p.k0)
    (mul_le_mul_of_nonneg_left hU' p.l0)

end Erdos1045.Tail
