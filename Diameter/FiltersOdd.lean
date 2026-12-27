module

public import Diameter.TailCenter
import Diameter.BuildAfterFiltersForm

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Finset Spectral Tail
open scoped ComplexConjugate

variable {n m : ℕ} [NeZero n] {l : ZMod n} {z : ZMod n → ℂ} {K G u w' B C : ℝ}

/-- Subtract the common part of both weights before using the triangle
inequality. This keeps the large orthogonal contribution exactly. -/
theorem two_weights (p q : ℂ) {a b g : ℝ}
    (ha : g ≤ a) (hb : g ≤ b) (hs : a + b ≤ 2 * K * g) :
    a * ‖p + q * Complex.I‖^2 + b * ‖p - q * Complex.I‖^2 ≤
      2 * g * (K * (‖p‖^2 + ‖q‖^2) + 2 * (K-1) * ‖p‖ * ‖q‖) := by
  have hp : ‖p + q * Complex.I‖^2 + ‖p - q * Complex.I‖^2 = 2 * (‖p‖^2 + ‖q‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hplus := norm_add_le p (q * Complex.I)
  have hminus := norm_sub_le p (q * Complex.I)
  rw [norm_mul, Complex.norm_I, mul_one] at hplus hminus
  linarith only [congrArg (fun x => g * x) hp,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hplus 2) (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hminus 2) (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_right hs (sq_nonneg (‖p‖ + ‖q‖))]

theorem mass_pair (z : ZMod n → ℂ) (hl : 3 ≤ l.val) (hu : l.val + 3 ≤ n)
    (hK : 1 ≤ K) (hk : (n : ℝ) ≤ (K - 1) * (2 * (n - 4 : ℝ))) :
    modeX z l + modeI z l ≤
      g n l.val / 2 * (K * (power (edgeReal z) l + power (edgeImag z) l) +
        2 * (K-1) * ‖hat (realList (edgeReal z)) l‖ * ‖hat (realList (edgeImag z)) l‖) := by
  let _ : NeZero l := ⟨by intro e; rw [e, ZMod.val_zero] at hl; omega⟩
  have hneg := ZMod.val_neg_of_ne_zero l
  have ha := g_le_b (by omega : 2 ≤ l.val) (by omega : l.val + 2 ≤ n)
  have hb := g_le_b (by omega : 2 ≤ n - l.val) (by omega : n - l.val + 2 ≤ n)
  rw [g_reflect (by omega : l.val ≤ n)] at hb
  have he (p q : ℂ) : ‖conj p + conj q * Complex.I‖ = ‖p - q * Complex.I‖ := by
    rw [← Complex.norm_conj (p - q * Complex.I), map_sub, map_mul, Complex.conj_I,
      mul_neg, sub_neg_eq_add]
  rw [modeX_add_modeI, show ∀ a b : ℝ, (n : ℝ) / 4 * (a+b) = (n * a + n * b) / 4 by
      intros; ring, edge_mode_mass z (by omega), edge_mode_mass z (by omega),
      hneg, realList_neg, realList_neg, he, power, power]
  have h := two_weights (hat (realList (edgeReal z)) l) (hat (realList (edgeImag z)) l)
    ha hb (b_pair_upper hl hu hK hk)
  linarith only [h]

/-- A single two by two test for all opposite pairs of interior frequencies. -/
structure OddPrice (n : ℕ) (K G u w' B C : ℝ) : Prop where
  weight : 1 ≤ K
  factor : (n : ℝ) ≤ (K - 1) * (2 * (n - 4 : ℝ))
  nonneg : 0 ≤ u
  other : 0 ≤ w'
  first : u / 2 ≤ C
  positive : 0 < w' - u*K - B
  disc : (u * (K-1))^2 * G ≤ (w' - u*K - B) * (2*C - (w'+u*K)*G)

namespace OddPrice

variable (h : OddPrice n K G u w' B C)

omit [NeZero n] in
include h in
theorem block {g p q M : ℝ} (hg : 0 ≤ g) (hh : g ≤ G)
    (hm : M ≤ g / 2 * (K * (p^2+q^2) + 2 * (K-1) * p * q)) :
    u * M + w' * (g*q^2 - g*p^2) / 2 ≤ C * q^2 - B * (g*p^2) / 2 := by
  let a := w' - u*K - B
  have ha : 0 < a := h.positive
  have hu := h.nonneg
  have hw := h.other
  have hk := h.weight
  have hK : 0 ≤ K := by linarith
  have he : (u*(K-1))^2 * g ≤ a * (2*C - (w'+u*K)*g) := by
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
      (h.disc.trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ w'+u*K)) _) ha.le))
  apply le_of_mul_le_mul_left _ ha
  have h₁ := mul_le_mul_of_nonneg_right he (sq_nonneg q)
  have h₂ := mul_nonneg hg (sq_nonneg (a*p-u*(K-1)*q))
  have h₃ := mul_le_mul_of_nonneg_left hm (mul_nonneg ha.le hu)
  unfold a at *
  linarith only [h₁, h₂, h₃]

end OddPrice

theorem anti_power_even (hm : n = 2 * m) {p : ZMod n → ℝ}
    (hp : ∀ i, p (i + m) = -p i) (he : Even l.val) : power p l = 0 := by
  have hw : (m : ZMod n) * l = 0 := by
    obtain ⟨j,hj⟩ := he
    conv_lhs => rhs; rw [← ZMod.natCast_zmod_val l, hj]
    rw [← Nat.cast_mul, show m * (j+j) = n*j by rw [hm]; ring, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]
  have h := hat_translate (realList p) m l
  have h' : (fun i => realList p (i+m)) = fun i => (-1 : ℂ) * realList p i := by
    funext i
    simp [realList, hp]
  rw [h', hat_const_mul, neg_one_mul, hw, w_zero, one_mul] at h
  rw [power, neg_eq_self.mp h, norm_zero, zero_pow (by decide : 2 ≠ 0)]

theorem odd_mode (hn : 6 ≤ n) (hm : n = 2 * m) (hz : ∀ i, z (i + m) = z i)
    (h : OddPrice n K G u w' B C)
    (hg : ∀ j, Odd j → 3 ≤ j → j + 3 ≤ n → g n j ≤ G) (l : ZMod n) :
    u * (modeX z l + modeI z l) +
      w' * (g n l.val * power (edgeImag z) l - g n l.val * power (edgeReal z) l) / 2 ≤
        C * power (edgeImag z) l - B * (g n l.val * power (edgeReal z) l) / 2 := by
  rcases Nat.even_or_odd l.val with he | ho
  · rw [even_mode_zero hm hz he, anti_power_even hm (edgeReal_shift hm hz) he,
      anti_power_even hm (edgeImag_shift hm hz) he]
    simp
  by_cases h' : 2 ≤ l.val ∧ l.val + 2 ≤ n
  · have h₀ : 3 ≤ l.val ∧ l.val + 3 ≤ n := by obtain ⟨k,hk⟩ := ho; omega
    exact h.block (g_nonneg _ _) (hg _ ho h₀.1 h₀.2)
      (mass_pair z h₀.1 h₀.2 h.weight h.factor)
  have hne : l ≠ 0 := by
    intro e
    simp [e] at ho
  rw [g, ite_eq_right h', zero_mul, zero_mul, sub_zero, mul_zero, zero_div, add_zero,
    mul_zero, zero_div, sub_zero]
  have hf := first_mode hn z
  have hv : power (edgeReal z) 1 = power (edgeImag z) 1 := by
    rw [power, power, edgeReal_closure (by omega) z, norm_mul, Complex.norm_I, mul_one]
  rw [hv] at hf
  have ht : u * (modeX z 1 + modeI z 1) ≤ C * power (edgeImag z) 1 := by
    linarith only [mul_le_mul_of_nonneg_left hf h.nonneg,
      mul_le_mul_of_nonneg_right h.first (power_nonneg (edgeImag z) 1)]
  rcases eq_one_or_neg_one hne h' with h₁ | h₁
  · rwa [h₁]
  · rwa [h₁, modeX_neg, modeI_neg, power_neg]

theorem center_penalty (hn : 6 ≤ n) (hm : n = 2 * m) (hz : ∀ i, z (i + m) = z i)
    (h : OddPrice n K G u w' B C)
    (hg : ∀ j, Odd j → 3 ≤ j → j + 3 ≤ n → g n j ≤ G) :
    (u+w') * imagEnergy z - (w'-u) * realEnergy z ≤
      C * ((n : ℝ)⁻¹ * ∑ i, (edgeImag z i)^2) - B * V (edgeReal z) := by
  have hs := sum_le_sum (s := univ) fun l _ => odd_mode hn hm hz h hg l
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum,
    sum_modeX, sum_modeI, power] at hs
  rw [← Tail.real_parseval]
  have he := edge_signed hm hz
  unfold V at he ⊢
  unfold realList at hs ⊢
  linarith only [hs, congrArg (fun x => w' * x) he]

end Erdos1045.Filters
