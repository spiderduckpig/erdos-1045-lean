module

public import Diameter.Defs
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Fourier analysis of the chord ratios of a regular polygon

We use the same cyclic grid for vertices and for edges indexed by their initial
vertex. Coefficients are normalized by the order, and energies of chord arrays
include half the sum over oriented chords. The zero offset has zero weight.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace Erdos1045.Spectral

variable {n : ℕ} [NeZero n]

/-- The positively oriented regular polygon. -/
def w (j : ZMod n) : ℂ := ZMod.stdAddChar j

@[simp] theorem w_zero : w (0 : ZMod n) = 1 := ZMod.stdAddChar.map_zero_eq_one

@[simp] theorem norm_w (j : ZMod n) : ‖w j‖ = 1 := Circle.norm_coe (ZMod.toCircle j)

theorem w_ne_zero (j : ZMod n) : w j ≠ 0 := Circle.coe_ne_zero (ZMod.toCircle j)

theorem w_injective : Function.Injective (w : ZMod n → ℂ) := ZMod.injective_stdAddChar

@[simp] theorem w_eq_one_iff {a : ZMod n} : w a = 1 ↔ a = 0 := by
  rw [← w_zero (n := n), w_injective.eq_iff]

theorem w_add (i j : ZMod n) : w (i + j) = w i * w j :=
  ZMod.stdAddChar.map_add_eq_mul i j

theorem w_neg (j : ZMod n) : w (-j) = (w j)⁻¹ := by
  exact ZMod.stdAddChar.map_neg_eq_inv j

@[simp] theorem conj_w (j : ZMod n) : conj (w j) = w (-j) := by
  rw [w_neg]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle j)).symm

theorem w_mul_nat (a : ZMod n) (h : ℕ) : w (a * (h : ZMod n)) = (w a) ^ h := by
  rw [mul_comm, ← nsmul_eq_mul]
  exact ZMod.stdAddChar.map_nsmul_eq_pow h a

theorem sum_w_mul (k : ZMod n) :
    ∑ j : ZMod n, w (j * k) = if k = 0 then (n : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk, ZMod.card]
  · rw [ite_eq_right hk]
    simp_rw [mul_comm _ k]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hk)

/-- The normalized Fourier coefficient on the cyclic grid. -/
def hat (f : ZMod n → ℂ) (k : ZMod n) : ℂ := (n : ℂ)⁻¹ * ZMod.dft f k

theorem hat_apply (f : ZMod n → ℂ) (k : ZMod n) :
    hat f k = (n : ℂ)⁻¹ * ∑ i, w (-(i * k)) * f i := by
  simp only [hat, ZMod.dft_apply, w, smul_eq_mul]

theorem hat_zero (f : ZMod n → ℂ) : hat f 0 = (n : ℂ)⁻¹ * ∑ i, f i := by
  rw [hat, ZMod.dft_apply_zero]

theorem hat_add (f g : ZMod n → ℂ) (k : ZMod n) :
    hat (fun i ↦ f i + g i) k = hat f k + hat g k := by
  simp only [hat_apply, mul_add, sum_add_distrib]

theorem hat_sub (f g : ZMod n → ℂ) (k : ZMod n) :
    hat (fun i ↦ f i - g i) k = hat f k - hat g k := by
  simp only [hat_apply, mul_sub, sum_sub_distrib]

theorem hat_mul_const (f : ZMod n → ℂ) (c : ℂ) (k : ZMod n) :
    hat (fun i ↦ f i * c) k = hat f k * c := by
  simp only [hat_apply, mul_assoc, sum_mul]

theorem hat_const_mul (c : ℂ) (f : ZMod n → ℂ) (k : ZMod n) :
    hat (fun i ↦ c * f i) k = c * hat f k := by
  simp_rw [mul_comm c, hat_mul_const]

theorem hat_conj (f : ZMod n → ℂ) (k : ZMod n) :
    hat (fun i ↦ conj (f i)) k = conj (hat f (-k)) := by
  simp only [hat_apply, mul_neg, neg_neg, map_mul, map_inv₀, map_natCast,
    map_sum, conj_w]

theorem hat_real_neg (f : ZMod n → ℝ) (k : ZMod n) :
    hat (fun i ↦ (f i : ℂ)) (-k) = conj (hat (fun i ↦ (f i : ℂ)) k) := by
  simpa only [neg_neg, Complex.conj_ofReal] using
    hat_conj (fun i ↦ (f i : ℂ)) (-k)

theorem hat_translate (f : ZMod n → ℂ) (a k : ZMod n) :
    hat (fun i ↦ f (i + a)) k = w (a * k) * hat f k := by
  rw [hat_apply, hat_apply, mul_left_comm (w _), Finset.mul_sum (a := w (a * k))]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun i ↦ ?_
  change w (-(i * k)) * f (i + a) = w (a * k) * (w (-((i + a) * k)) * f (i + a))
  rw [← mul_assoc, ← w_add, show a * k + -((i + a) * k) = -(i * k) by ring]

theorem hat_div_w (f : ZMod n → ℂ) (k : ZMod n) :
    hat (fun i ↦ f i / w i) k = hat f (k + 1) := by
  simp only [hat_apply, div_eq_mul_inv, ← w_neg]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, ← w_add, show -(i * k) + -i = -(i * (k + 1)) by ring, mul_comm]

theorem inversion (f : ZMod n → ℂ) (i : ZMod n) :
    ∑ k, hat f k * w (i * k) = f i := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) i
  rw [ZMod.invDFT_apply] at h
  simp only [smul_eq_mul] at h
  rw [← h]
  simp only [hat, w, mul_sum, mul_assoc, mul_comm i]
  exact sum_congr rfl fun k _ ↦ by rw [mul_comm (ZMod.dft f k)]

theorem sum_mul_eq_sum_hat (f g : ZMod n → ℂ) :
    ∑ i, f i * g i = (n : ℂ) * ∑ k, hat f k * hat g (-k) := by
  calc
    _ = ∑ i, (∑ k, hat f k * w (i * k)) * g i := by simp only [inversion]
    _ = ∑ k, hat f k * ∑ i, w (i * k) * g i := by
      simp only [sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [hat_apply g, mul_neg, neg_neg]
      rw [mul_left_comm (n : ℂ), mul_inv_cancel_left₀ (NeZero.ne (n : ℂ))]

/-- Parseval's identity with normalized coefficients. -/
theorem parseval (f : ZMod n → ℂ) :
    ∑ i, ‖f i‖ ^ 2 = (n : ℝ) * ∑ k, ‖hat f k‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [hat_conj, neg_neg, Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_natCast] using
    sum_mul_eq_sum_hat f (fun i ↦ conj (f i))

/-- Geometric sum giving the chord of a monomial in the regular polygon. -/
def D (k : ℕ) (a : ZMod n) : ℂ := ∑ h ∈ range k, w (a * (h : ZMod n))

@[simp] theorem D_zero (k : ℕ) : D k (0 : ZMod n) = k := by simp [D]

@[simp] theorem D_zero_left (a : ZMod n) : D 0 a = 0 := by simp [D]

@[simp] theorem D_one (a : ZMod n) : D 1 a = 1 := by simp [D]

theorem D_mul (k : ℕ) (a : ZMod n) : D k a * (w a - 1) = w (a * (k : ZMod n)) - 1 := by
  simp only [D, w_mul_nat, geom_sum_mul]

theorem D_eq_div (k : ℕ) {a : ZMod n} (ha : a ≠ 0) :
    D k a = (w (a * (k : ZMod n)) - 1) / (w a - 1) := by
  exact (eq_div_iff (sub_ne_zero.mpr (mt w_eq_one_iff.mp ha))).mpr (D_mul k a)

theorem sum_w_mul_conj_w (h j : ZMod n) :
    ∑ a : ZMod n, w (a * h) * conj (w (a * j)) = if h = j then (n : ℂ) else 0 := by
  simp only [conj_w, ← w_add, ← sub_eq_add_neg, ← mul_sub, sum_w_mul, sub_eq_zero]

theorem sum_D_mul_conj_w {k j : ℕ} (hk : k ≤ n) (hj : j < k) :
    ∑ a : ZMod n, D k a * conj (w (a * (j : ZMod n))) = (n : ℂ) := by
  simp only [D, sum_mul]
  rw [sum_comm, sum_eq_single_of_mem j (mem_range.mpr hj)]
  · rw [sum_w_mul_conj_w, ite_eq_left rfl]
  intro h hh hne
  have hne' : (h : ZMod n) ≠ j := by
    intro e
    have v := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hh) hk),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le hj hk)] at v
    exact hne v
  rw [sum_w_mul_conj_w, ite_eq_right hne']

/-- Gram matrix of the geometric sums, including the zero offset. -/
theorem sum_D_mul_conj_D {k l : ℕ} (hk : k ≤ n) (hl : l ≤ k) :
    ∑ a : ZMod n, D k a * conj (D l a) = (n : ℂ) * l := by
  have hd (a : ZMod n) : D l a = ∑ j ∈ range l, w (a * (j : ZMod n)) := rfl
  simp only [hd, map_sum, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _j ∈ range l, (n : ℂ) := sum_congr rfl fun j hj ↦
      sum_D_mul_conj_w hk (lt_of_lt_of_le (mem_range.mp hj) hl)
    _ = _ := by simp [mul_comm]

theorem sum_D_mul_conj_D_nonzero {k l : ℕ} (hk : k ≤ n) (hl : l ≤ k) :
    ∑ a ∈ (univ : Finset (ZMod n)).erase 0, D k a * conj (D l a) =
      ((n : ℂ) - k) * l := by
  rw [sum_erase_eq_sub (mem_univ _), sum_D_mul_conj_D hk hl, D_zero, D_zero, map_natCast]
  ring

/-- The squared chord multiplier of the k-th vertex mode. -/
theorem sum_norm_D_sq {k : ℕ} (hk : k ≤ n) :
    ∑ a ∈ (univ : Finset (ZMod n)).erase 0, ‖D k a‖ ^ 2 =
      (k : ℝ) * (n - (k : ℝ)) := by
  apply Complex.ofReal_injective
  rw [mul_comm]
  simpa only [Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast] using
    sum_D_mul_conj_D_nonzero hk le_rfl

/-- At nonzero offsets the complementary monomial equals the negative of
the interior powers after conjugation. -/
theorem D_complement {k l : ℕ} (h : k + l = n + 2) (hk : 1 ≤ k)
    {a : ZMod n} (ha : a ≠ 0) :
    D l a = 1 - conj (D (k - 1) a) := by
  have he : (l : ZMod n) = 1 - ((k - 1 : ℕ) : ZMod n) := by
    have e : (k : ZMod n) + l = 0 + 2 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_self] using
        congrArg (Nat.cast : ℕ → ZMod n) h
    rw [Nat.cast_sub hk, Nat.cast_one]
    linear_combination e
  have hw : w a - 1 ≠ 0 := sub_ne_zero.mpr (mt w_eq_one_iff.mp ha)
  have hwa := w_ne_zero a
  rw [D_eq_div l ha, D_eq_div (k - 1) ha, he, mul_sub, mul_one, sub_eq_add_neg a,
    w_add]
  simp only [map_div₀, map_sub, map_one, conj_w, w_neg a]
  rw [show (w a)⁻¹ - 1 = -(w a - 1) / w a by field_simp; ring]
  field_simp
  ring

/-- The product sum without conjugation, for the two vertex modes
whose chord frequencies are negatives of one another. -/
theorem sum_D_mul_D_nonzero {k l : ℕ} (h : k + l = n + 2) (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∑ a ∈ (univ : Finset (ZMod n)).erase 0, D k a * D l a =
      -((k : ℂ) - 2) * (n - (k : ℂ)) := by
  calc
    _ = ∑ a ∈ (univ : Finset (ZMod n)).erase 0,
        (D k a * conj (D 1 a) - D k a * conj (D (k - 1) a)) := by
      refine sum_congr rfl fun a ha ↦ ?_
      rw [D_complement h (by omega) (mem_erase.mp ha).1, D_one, map_one, mul_sub]
    _ = _ := by
      rw [sum_sub_distrib, sum_D_mul_conj_D_nonzero hkn (by omega : 1 ≤ k),
        sum_D_mul_conj_D_nonzero hkn (Nat.sub_le k 1), Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_one]
      ring

/-- Ratio of the displacement from i to i+a to the corresponding regular chord. -/
def chord (z : ZMod n → ℂ) (a i : ZMod n) : ℂ :=
  (z (i + a) - z i) / (w (i + a) - w i)

@[simp] theorem chord_zero (z : ZMod n → ℂ) (i : ZMod n) : chord z 0 i = 0 := by
  simp [chord]

theorem chord_reverse (z : ZMod n → ℂ) (a i : ZMod n) :
    chord z (-a) (i + a) = chord z a i := by
  simp only [chord, add_neg_cancel_right, ← neg_sub (z (i + a)), ← neg_sub (w (i + a)),
    neg_div_neg_eq]

theorem chord_sub (z y : ZMod n → ℂ) (a i : ZMod n) :
    chord (fun j ↦ z j - y j) a i = chord z a i - chord y a i := by
  simp only [chord, ← sub_div]
  congr 1
  ring

theorem chord_w {a : ZMod n} (ha : a ≠ 0) (i : ZMod n) : chord w a i = 1 := by
  have h : w (i + a) ≠ w i := by
    intro e
    have he : i + a = i + 0 := by rw [add_zero]; exact w_injective e
    exact ha (add_left_cancel he)
  exact div_self (sub_ne_zero.mpr h)

/-- Fourier transform in the initial vertex at fixed nonzero offset. -/
theorem hat_chord (z : ZMod n → ℂ) {a : ZMod n} (ha : a ≠ 0) (l : ZMod n) :
    hat (chord z a) l = hat z (l + 1) * D (l + 1).val a := by
  have hw : w a - 1 ≠ 0 := sub_ne_zero.mpr (mt w_eq_one_iff.mp ha)
  have hc : (fun i ↦ chord z a i * (w a - 1)) =
      fun i ↦ (z (i + a) - z i) / w i := by
    funext i
    rw [chord, w_add, show w i * w a - w i = w i * (w a - 1) by ring,
      div_mul_eq_div_div, div_mul_cancel₀ _ hw]
  apply mul_right_cancel₀ hw
  rw [← hat_mul_const, hc, hat_div_w, hat_sub, hat_translate, mul_assoc, D_mul,
    ZMod.natCast_zmod_val]
  ring

theorem hat_chord_zero (z : ZMod n → ℂ) {a : ZMod n} (ha : a ≠ 0) :
    hat (chord z a) 0 = hat z 1 := by
  have hn : 1 < n := by
    have := a.val_lt
    have h : a.val ≠ 0 := by
      intro h
      exact ha (by rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero])
    omega
  rw [hat_chord z ha, zero_add, show (1 : ZMod n).val = 1 by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt hn, D_one, mul_one]

theorem hat_chord_neg_one (z : ZMod n → ℂ) {a : ZMod n} (ha : a ≠ 0) :
    hat (chord z a) (-1) = 0 := by
  rw [hat_chord z ha, neg_add_cancel, ZMod.val_zero, D_zero_left, mul_zero]

/-- The unordered pair sum of squared absolute chord ratios. -/
def energy (z : ZMod n → ℂ) : ℝ := (∑ a, ∑ i, ‖chord z a i‖ ^ 2) / 2

theorem sum_norm_chord_sq (z : ZMod n → ℂ) {a : ZMod n} (ha : a ≠ 0) :
    ∑ i, ‖chord z a i‖ ^ 2 =
      (n : ℝ) * ∑ k : ZMod n, ‖hat z k‖ ^ 2 * ‖D k.val a‖ ^ 2 := by
  rw [parseval]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun l ↦ ?_
  change ‖hat (chord z a) l‖ ^ 2 = ‖hat z (l + 1)‖ ^ 2 * ‖D (l + 1).val a‖ ^ 2
  rw [hat_chord z ha, norm_mul, mul_pow]

/-- Diagonalization of chord energy. The constant coefficient is unrestricted. -/
theorem energy_eq_sum (z : ZMod n → ℂ) :
    energy z = (n : ℝ) / 2 *
      ∑ k : ZMod n, (k.val : ℝ) * (n - (k.val : ℝ)) * ‖hat z k‖ ^ 2 := by
  unfold energy
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod n))]
  simp only [chord_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero, add_zero]
  have he : (∑ a ∈ (univ : Finset (ZMod n)).erase 0, ∑ i, ‖chord z a i‖ ^ 2) =
      ∑ a ∈ (univ : Finset (ZMod n)).erase 0,
        (n : ℝ) * ∑ k : ZMod n, ‖hat z k‖ ^ 2 * ‖D k.val a‖ ^ 2 :=
    sum_congr rfl fun _ ha ↦ sum_norm_chord_sq z (mem_erase.mp ha).1
  rw [he, ← Finset.mul_sum, sum_comm]
  simp_rw [← Finset.mul_sum, sum_norm_D_sq (ZMod.val_lt _).le]
  rw [div_mul_eq_mul_div]
  congr 2
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

end Erdos1045.Spectral
