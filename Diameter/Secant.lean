module

public import Diameter.Defs
public import Diameter.SecantScalar
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Global log-product comparison on a fixed contact graph

The logarithm is estimated one unordered pair at a time. Each prescribed
contact contributes an exact polynomial identity, so its multiplier can have
either sign. At a stationary reference only the homogeneous term remains.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open Finset

variable {n : ℕ}

def linear (z₀ x : Fin n → ℂ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Iio i, 2 * ((x i - x j) / (z₀ i - z₀ j)).re

def quadratic (z₀ x : Fin n → ℂ) (L K : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Iio i,
    (K i j * ((x i - x j) / (z₀ i - z₀ j)).im ^ 2 -
     L i j * ((x i - x j) / (z₀ i - z₀ j)).re ^ 2)

/-- Sector certificate for each unordered pair, in the reference frame. -/
def Bounds (z₀ z : Fin n → ℂ) (L K : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, j < i → ∃ h, Sector ((z i - z j) / (z₀ i - z₀ j)) h (L i j) (K i j)

variable {ι : Type*}

/-- The selected chord vectors. The endpoint table need not be injective. -/
def chord (z : Fin n → ℂ) (e : ι → Fin n × Fin n) (a : ι) : ℂ :=
  z (e a).1 - z (e a).2

def Contacts (z : Fin n → ℂ) (e : ι → Fin n × Fin n) : Prop :=
  ∀ a, ‖chord z e a‖ = 2

variable [Fintype ι]

def contact (z : Fin n → ℂ) (e : ι → Fin n × Fin n) (lam : ι → ℝ) : ℝ :=
  ∑ a, lam a * (‖chord z e a‖ ^ 2 / 4 - 1)

def contactLinear (z₀ x : Fin n → ℂ) (e : ι → Fin n × Fin n) (lam : ι → ℝ) : ℝ :=
  ∑ a, lam a * ((chord z₀ e a).re * (chord x e a).re +
    (chord z₀ e a).im * (chord x e a).im) / 2

def contactQuad (x : Fin n → ℂ) (e : ι → Fin n × Fin n) (lam : ι → ℝ) : ℝ :=
  ∑ a, lam a * ‖chord x e a‖ ^ 2 / 4

/-- The inhomogeneous polynomial for an exclusion test with log target `t`. -/
def polynomial (z₀ x : Fin n → ℂ) (L K : Fin n → Fin n → ℝ)
    (e : ι → Fin n × Fin n) (lam : ι → ℝ) (t : ℝ) : ℝ :=
  Real.log (Δ z₀) - t - contact z₀ e lam +
    (linear z₀ x - contactLinear z₀ x e lam) +
    (quadratic z₀ x L K - contactQuad x e lam)

/-- The homogeneous polynomial for a stationary comparison. -/
def homogeneous (z₀ x : Fin n → ℂ) (L K : Fin n → Fin n → ℝ)
    (e : ι → Fin n × Fin n) (lam : ι → ℝ) : ℝ :=
  quadratic z₀ x L K - contactQuad x e lam

/-- The ordered product is the product of squared lengths over unordered pairs.
This identity also holds for configurations with a collision. -/
theorem Δ_eq_prod (z : Fin n → ℂ) :
    Δ z = ∏ i, ∏ j ∈ Iio i, ‖z i - z j‖ ^ 2 := by
  have he (i : Fin n) : univ.erase i = Ioi i ∪ Iio i := by
    ext j
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Ioi, mem_Iio]
    exact ne_iff_lt_or_gt.trans or_comm
  have hs : (∏ i, ∏ j ∈ Ioi i, ‖z i - z j‖) = ∏ i, ∏ j ∈ Iio i, ‖z i - z j‖ := by
    rw [prod_sigma', prod_sigma']
    refine prod_nbij' (fun i ↦ ⟨i.2, i.1⟩) (fun i ↦ ⟨i.2, i.1⟩) ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
    · exact fun i _ ↦ norm_sub_rev _ _
  unfold Δ
  simp_rw [he, prod_union (disjoint_Ioi_Iio _)]
  rw [prod_mul_distrib, hs]
  simp only [sq, prod_mul_distrib]

/-- The log formula uses the same set of pairs as the quadratic form. -/
theorem log_Δ {z : Fin n → ℂ} (hz : Function.Injective z) :
    Real.log (Δ z) = ∑ i, ∑ j ∈ Iio i, 2 * Real.log ‖z i - z j‖ := by
  have hn (i : Fin n) (j : Fin n) (hj : j ∈ Iio i) : ‖z i - z j‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz.ne (mem_Iio.mp hj).ne')))
  rw [Δ_eq_prod, Real.log_prod (fun i _ ↦ prod_ne_zero_iff.mpr (hn i))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_prod (hn i)]
  simp only [Real.log_pow, Nat.cast_ofNat]

/-- One exact log difference, including its constant reference term. -/
theorem log_ratio {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    2 * Real.log ‖a‖ - 2 * Real.log ‖b‖ = 2 * Real.log ‖a / b‖ := by
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb), mul_sub]

theorem log_Δ_sub {z₀ z : Fin n → ℂ} (h₀ : Function.Injective z₀)
    (hz : Function.Injective z) :
    Real.log (Δ z) - Real.log (Δ z₀) =
      ∑ i, ∑ j ∈ Iio i, 2 * Real.log ‖(z i - z j) / (z₀ i - z₀ j)‖ := by
  rw [log_Δ hz, log_Δ h₀]
  simp_rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ ?_
  have hij := (mem_Iio.mp hj).ne'
  exact log_ratio (sub_ne_zero.mpr (hz.ne hij)) (sub_ne_zero.mpr (h₀.ne hij))

/-- An exact rewrite of the perturbation as the chord ratio minus one. -/
theorem chord_ratio_sub_one {z₀ z : Fin n → ℂ} (h₀ : Function.Injective z₀)
    {i j : Fin n} (hij : j < i) :
    ((z i - z j) / (z₀ i - z₀ j)).re - 1 =
      (((z - z₀) i - (z - z₀) j) / (z₀ i - z₀ j)).re ∧
    ((z i - z j) / (z₀ i - z₀ j)).im =
      (((z - z₀) i - (z - z₀) j) / (z₀ i - z₀ j)).im := by
  have he : ((z - z₀) i - (z - z₀) j) / (z₀ i - z₀ j) =
      (z i - z j) / (z₀ i - z₀ j) - 1 := by
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, sub_div,
      div_self (sub_ne_zero.mpr (h₀.ne hij.ne'))]
  simp only [he, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    and_self]

/-- Global quadratic comparison, with no linearization of the contacts. -/
theorem log_Δ_le {z₀ z : Fin n → ℂ} {L K : Fin n → Fin n → ℝ}
    (h₀ : Function.Injective z₀) (hz : Function.Injective z) (H : Bounds z₀ z L K) :
    Real.log (Δ z) - Real.log (Δ z₀) ≤
      linear z₀ (z - z₀) + quadratic z₀ (z - z₀) L K := by
  rw [log_Δ_sub h₀ hz, linear, quadratic]
  simp_rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ ?_
  have hij := mem_Iio.mp hj
  obtain ⟨_, hs⟩ := H i j hij
  have hc := hs.log_le (div_ne_zero (sub_ne_zero.mpr (hz.ne hij.ne'))
    (sub_ne_zero.mpr (h₀.ne hij.ne')))
  have ⟨hre, him⟩ := chord_ratio_sub_one (z := z) h₀ hij
  rwa [hre, him] at hc

variable {z₀ z x : Fin n → ℂ} {e : ι → Fin n × Fin n}
  {lam : ι → ℝ} {L K : Fin n → Fin n → ℝ}

theorem Contacts.zero (h : Contacts z e) (lam : ι → ℝ) : contact z e lam = 0 := by
  refine sum_eq_zero fun a _ ↦ ?_
  rw [h a]
  ring

/-- The squared length has no remainder beyond the second-order term. -/
theorem norm_sq_expand (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (a.re * b.re + a.im * b.im) + ‖b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  ring

theorem contact_add (z₀ x : Fin n → ℂ) (e : ι → Fin n × Fin n) (lam : ι → ℝ) :
    contact (z₀ + x) e lam =
      contact z₀ e lam + contactLinear z₀ x e lam + contactQuad x e lam := by
  unfold contact contactLinear contactQuad
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  have he : chord (z₀ + x) e a = chord z₀ e a + chord x e a := by
    simp only [chord, Pi.add_apply]
    ring
  rw [he, norm_sq_expand]
  ring

theorem Contacts.expansion (h : Contacts z e) (z₀ : Fin n → ℂ) (lam : ι → ℝ) :
    contact z₀ e lam + contactLinear z₀ (z - z₀) e lam + contactQuad (z - z₀) e lam = 0 := by
  rw [← contact_add, add_sub_cancel, h.zero]

/-- The exclusion comparison is valid for every real list of multipliers. -/
theorem polynomial_upper (h₀ : Function.Injective z₀) (hz : Function.Injective z)
    (H : Bounds z₀ z L K) (hc : Contacts z e) (lam : ι → ℝ) (t : ℝ) :
    Real.log (Δ z) - t ≤ polynomial z₀ (z - z₀) L K e lam t := by
  unfold polynomial
  linarith only [log_Δ_le h₀ hz H, hc.expansion z₀ lam]

/-- Exact cancellation of constant and first-order terms at the stationary reference. -/
theorem polynomial_eq_homogeneous (h₀ : Contacts z₀ e)
    (hlin : linear z₀ x = contactLinear z₀ x e lam) :
    polynomial z₀ x L K e lam (Real.log (Δ z₀)) = homogeneous z₀ x L K e lam := by
  simp [polynomial, homogeneous, h₀.zero lam, hlin]

theorem homogeneous_upper (h₀ : Function.Injective z₀) (hz : Function.Injective z)
    (H : Bounds z₀ z L K) (hc₀ : Contacts z₀ e) (hc : Contacts z e)
    (hlin : linear z₀ (z - z₀) = contactLinear z₀ (z - z₀) e lam) :
    Real.log (Δ z) - Real.log (Δ z₀) ≤ homogeneous z₀ (z - z₀) L K e lam :=
  (polynomial_upper h₀ hz H hc lam _).trans_eq (polynomial_eq_homogeneous hc₀ hlin)

end Erdos1045.Secant
