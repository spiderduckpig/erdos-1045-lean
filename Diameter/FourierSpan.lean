module

public import Diameter.FourierProjection
import Diameter.BuildAfterConeSecond

/-!
# Point evaluation on the real chord offset spaces

The possible lists at frequency l extend across offset zero to polynomials
in at most min(l,n-l)+1 consecutive powers. The bound accounts for deleting
that offset.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace Erdos1045.Spectral

section Orthogonality

variable {ι κ : Type*} [Fintype ι]

/-- Orthogonal columns restricted to a specified finite set. -/
def OrthogonalOn (s : Finset κ) (v : κ → ι → ℂ) : Prop :=
  ∀ k ∈ s, ∀ j ∈ s, k ≠ j → ∑ i, v k i * conj (v j i) = 0

theorem OrthogonalOn.coefficient {s : Finset κ} {v : κ → ι → ℂ}
    (hv : OrthogonalOn s v) (c : κ → ℂ) {k : κ} (hk : k ∈ s) :
    ∑ i, v k i * conj (∑ j ∈ s, c j * v j i) =
      conj (c k) * ((∑ i, ‖v k i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [map_sum, map_mul, mul_sum]
  rw [sum_comm, sum_eq_single_of_mem k hk]
  · simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  intro j hj hjk
  simp_rw [mul_left_comm (v k _) (conj (c j)), ← mul_sum, hv k hk j hj (Ne.symm hjk),
    mul_zero]

theorem OrthogonalOn.sum_sq {s : Finset κ} {v : κ → ι → ℂ}
    (hv : OrthogonalOn s v) (c : κ → ℂ) :
    ∑ i, ‖∑ j ∈ s, c j * v j i‖ ^ 2 =
      ∑ j ∈ s, ‖c j‖ ^ 2 * ∑ i, ‖v j i‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, ← Complex.mul_conj']
  calc
    _ = ∑ j ∈ s, c j * ∑ i, v j i * conj (∑ k ∈ s, c k * v k i) := by
      simp only [sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun j hj ↦ ?_
      rw [hv.coefficient c hj, ← mul_assoc]
      simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.mul_conj']

end Orthogonality

variable {n : ℕ} [NeZero n]

def poly (k : ℕ) (c : ℕ → ℂ) (a : ZMod n) : ℂ :=
  ∑ h ∈ range k, c h * w (a * (h : ZMod n))

theorem poly_sum_sq {k : ℕ} (hk : k ≤ n) (c : ℕ → ℂ) :
    ∑ a : ZMod n, ‖poly k c a‖ ^ 2 = (n : ℝ) * ∑ h ∈ range k, ‖c h‖ ^ 2 := by
  have h : OrthogonalOn (range k) (fun j (a : ZMod n) ↦ w (a * (j : ZMod n))) := by
    intro i hi j hj hij
    have hne : (i : ZMod n) ≠ (j : ZMod n) := by
      intro he
      have hval := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hk),
        ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hk)] at hval
      exact hij hval
    rw [sum_w_mul_conj_w, ite_eq_right hne]
  unfold poly
  rw [h.sum_sq]
  simp [ZMod.card, mul_sum, mul_comm]

theorem poly_le {k : ℕ} (hk : k ≤ n) (c : ℕ → ℂ) (a : ZMod n) :
    (n : ℝ) * ‖poly k c a‖ ^ 2 ≤ k * ∑ j : ZMod n, ‖poly k c j‖ ^ 2 := by
  have h₁ : ‖poly k c a‖ ≤ ∑ h ∈ range k, ‖c h‖ := by
    unfold poly
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [norm_mul, norm_w, mul_one]
  have h₂ : (∑ h ∈ range k, ‖c h‖) ^ 2 ≤ k * ∑ h ∈ range k, ‖c h‖ ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (range k) (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖c j‖)
  rw [poly_sum_sq hk, mul_left_comm (k : ℝ)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans h₂)
    (by positivity)

theorem poly_le_erase {k : ℕ} (hk : k < n) (c : ℕ → ℂ) (a : ZMod n) :
    ‖poly k c a‖ ^ 2 ≤ (k : ℝ) / (n - (k : ℝ)) *
      ∑ j ∈ univ.erase (0 : ZMod n), ‖poly k c j‖ ^ 2 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have hd : 0 < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast hk)
  have ha := poly_le hk.le c a
  have hz := poly_le hk.le c (0 : ZMod n)
  rw [sum_erase_eq_sub (mem_univ _), div_mul_eq_mul_div, le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ hN
  linarith only [mul_le_mul_of_nonneg_left ha hd.le,
    mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) k)]

/-- Two endpoint coefficients and a common interior coefficient. -/
def offsetCoeffs (l : ℕ) (x y : ℂ) (h : ℕ) : ℂ :=
  x - y + (if h = 0 then y else 0) + (if h = l then y else 0)

theorem poly_offsetCoeffs (l : ℕ) (x y : ℂ) (a : ZMod n) :
    poly (l + 1) (offsetCoeffs l x y) a =
      x * D (l + 1) a + y * (1 - D l a) := by
  unfold poly offsetCoeffs
  simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_range,
    Nat.zero_lt_succ, lt_add_one, ite_true, Nat.cast_zero, mul_zero,
    w_zero, mul_one, ← mul_sum]
  unfold D
  rw [sum_range_succ]
  ring

/-- Real-part span on positive frequencies. -/
theorem reHat_chord_poly (z : ZMod n → ℂ) {l : ZMod n}
    (hl : 2 ≤ l.val) (hn : l.val + 2 ≤ n) :
    ∃ c : ℕ → ℂ, ∀ a : ZMod n, a ≠ 0 →
      reHat (chord z a) l = poly (l.val + 1) c a := by
  refine ⟨offsetCoeffs l.val (hat z (l + 1) / 2) (conj (hat z (-l + 1)) / 2), ?_⟩
  intro a ha
  have hd := D_complement (show l.val + 1 + (n - l.val + 1) = n + 2 by omega)
    (by omega) ha
  rw [Nat.add_sub_cancel] at hd
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [two_reHat, hat_chord z ha, hat_chord z ha, val_add_one (by omega),
    val_neg_add_one hl, hd, map_mul, map_sub, map_one, starRingEnd_self_apply,
    poly_offsetCoeffs]
  ring

/-- The diagonal bound after removing the zero offset. -/
def leverage (n l : ℕ) : ℝ :=
  let d := min l (n - l)
  ((d : ℝ) + 1) / (n - (d : ℝ) - 1)

theorem leverage_pos {n l : ℕ} (_hl : 2 ≤ l) (hn : l + 2 ≤ n) : 0 < leverage n l := by
  have h : ((min l (n - l) : ℕ) : ℝ) + 1 < n := by
    exact_mod_cast (show min l (n - l) + 1 < n by omega)
  unfold leverage
  dsimp
  exact div_pos (by positivity) (by linarith)

theorem reHat_chord_pos_le (z : ZMod n → ℂ) {l : ZMod n}
    (hl : 2 ≤ l.val) (hn : l.val + 2 ≤ n) {a : ZMod n} (ha : a ≠ 0) :
    ‖reHat (chord z a) l‖ ^ 2 ≤
      ((l.val : ℝ) + 1) / (n - (l.val : ℝ) - 1) *
        ∑ j ∈ univ.erase (0 : ZMod n), ‖reHat (chord z j) l‖ ^ 2 := by
  obtain ⟨c, hc⟩ := reHat_chord_poly z hl hn
  have hs : (∑ j ∈ univ.erase (0 : ZMod n), ‖reHat (chord z j) l‖ ^ 2) =
      ∑ j ∈ univ.erase (0 : ZMod n), ‖poly (l.val + 1) c j‖ ^ 2 :=
    sum_congr rfl fun j hj ↦ by rw [hc j (mem_erase.mp hj).1]
  rw [hs, hc _ ha]
  have h := poly_le_erase (by omega : l.val + 1 < n) c a
  rwa [Nat.cast_add, Nat.cast_one, ← sub_sub] at h

theorem reHat_chord_le (z : ZMod n → ℂ) {l : ZMod n}
    (hl : 2 ≤ l.val) (hn : l.val + 2 ≤ n) (a : ZMod n) :
    ‖reHat (chord z a) l‖ ^ 2 ≤ leverage n l.val *
        ∑ j ∈ univ.erase (0 : ZMod n), ‖reHat (chord z j) l‖ ^ 2 := by
  by_cases ha : a = 0
  · have h : reHat (chord z 0) l = 0 := by simp [reHat, hat_apply]
    rw [ha, h, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (leverage_pos hl hn).le (sum_nonneg fun _ _ ↦ sq_nonneg _)
  unfold leverage
  dsimp
  rcases le_total l.val (n-l.val) with h | h
  · rw [min_eq_left h]
    exact reHat_chord_pos_le z hl hn ha
  rw [min_eq_right h]
  have h0 : l ≠ 0 := fun e ↦ by rw [(ZMod.val_eq_zero _).mpr e] at hl; omega
  have hv := neg_val h0
  have he := reHat_chord_pos_le z (by omega : 2 ≤ (-l).val) (by omega) ha
  simpa only [hv, reHat_neg, Complex.norm_conj] using he

end Erdos1045.Spectral
