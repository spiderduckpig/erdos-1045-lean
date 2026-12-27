module

public import Diameter.Defs
public import Diameter.TailCoefficients
public import Diameter.TailFrame

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n] {z : ZMod n → ℂ} {l : ZMod n} {K : ℝ}

def power (p : ZMod n → ℝ) (l : ZMod n) : ℝ := ‖hat (realList p) l‖ ^ 2

theorem power_nonneg (p : ZMod n → ℝ) (l : ZMod n) : 0 ≤ power p l := sq_nonneg _

theorem power_neg (p : ZMod n → ℝ) (l : ZMod n) : power p (-l) = power p l := by
  rw [power, realList_neg, Complex.norm_conj, power]

theorem edge_mode_mass (z : ZMod n → ℂ) (hl : l.val + 1 < n) :
    (n : ℝ) * modeMass z l = b n (l.val + 1) *
      ‖hat (realList (edgeReal z)) l + hat (realList (edgeImag z)) l * Complex.I‖ ^ 2 := by
  rw [modeMass_eq_edge z hl, ← edge_mode_split, norm_mul, Complex.norm_natCast]
  ring

def Pure (z : ZMod n → ℂ) (l : ZMod n) : Prop :=
  hat (realList (edgeReal z)) l = 0 ∨ hat (realList (edgeImag z)) l = 0

theorem Pure.neg (h : Pure z l) : Pure z (-l) := by
  simpa only [Pure, realList_neg, map_eq_zero] using h

theorem Pure.mass (h : Pure z l) (hl : l.val + 1 < n) :
    (n : ℝ) * modeMass z l =
      b n (l.val + 1) * (power (edgeReal z) l + power (edgeImag z) l) := by
  rw [edge_mode_mass z hl]
  rcases h with h | h <;> simp [power, h]

theorem Pure.interior (h : Pure z l) (hl : 3 ≤ l.val) (hu : l.val + 3 ≤ n)
    (hb : b n (l.val + 1) + b n (n - l.val + 1) ≤ 2 * K * g n l.val) :
    modeX z l + modeI z l ≤
      K / 2 * g n l.val * (power (edgeReal z) l + power (edgeImag z) l) := by
  let _ : NeZero l := ⟨by intro e; rw [e, ZMod.val_zero] at hl; omega⟩
  have hneg := ZMod.val_neg_of_ne_zero l
  rw [modeX_add_modeI, show ∀ a b : ℝ, (n : ℝ) / 4 * (a+b) = (n * a + n * b) / 4 by
    intros; ring, h.mass (by omega), h.neg.mass (by omega), hneg, power_neg, power_neg]
  linarith only [mul_le_mul_of_nonneg_right hb
    (add_nonneg (power_nonneg (edgeReal z) l) (power_nonneg (edgeImag z) l))]

theorem even_mode_zero (hm : n = 2 * m) (hz : ∀ i, z (i + m) = z i)
    (hl : Even l.val) : modeX z l + modeI z l = 0 := by
  have hw : (m : ZMod n) * l = 0 := by
    obtain ⟨j,hj⟩ := hl
    conv_lhs => rhs; rw [← ZMod.natCast_zmod_val l, hj]
    rw [← Nat.cast_mul, show m * (j+j) = n*j by rw [hm]; ring, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]
  have he (k : ZMod n) (hk : (m : ZMod n) * k = 0) : modeMass z k = 0 := by
    refine sum_eq_zero fun a _ => ?_
    have h := hat_translate (chord z a) m k
    have h' : (fun i => chord z a (i+m)) = fun i => (-1 : ℂ) * chord z a i := by
      funext i
      rw [chord_shift hm hz, neg_one_mul]
    rw [h', hat_const_mul, neg_one_mul, hk, w_zero, one_mul] at h
    rw [neg_eq_self.mp h, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [modeX_add_modeI, he l hw, he (-l) (by rw [mul_neg, hw, neg_zero]), add_zero, mul_zero]

theorem first_mode (hn : 6 ≤ n) (z : ZMod n → ℂ) :
    modeX z 1 + modeI z 1 ≤ power (edgeReal z) 1 / 2 := by
  have hv : (1 : ZMod n).val = 1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (show 1 < n by omega)
  have h := edge_mode_mass z (l := 1) (by omega)
  rw [hv, show (1 : ℕ) + 1 = 2 by rfl, ← edgeReal_closure (by omega) z, ← two_mul (hat (realList (edgeReal z)) 1),
    norm_mul, Complex.norm_two] at h
  rw [modeX_add_modeI, modeMass_neg_one, add_zero, div_mul_eq_mul_div, h, power]
  linarith only [mul_le_mul_of_nonneg_right (b_two n hn)
    (sq_nonneg ‖hat (realList (edgeReal z)) 1‖)]

def firstCost (z : ZMod n → ℂ) (l : ZMod n) : ℝ :=
  (if l = 1 then power (edgeReal z) 1 / 2 else 0) +
    (if l = -1 then power (edgeReal z) 1 / 2 else 0)

theorem firstCost_sum (z : ZMod n → ℂ) :
    ∑ l, firstCost z l = power (edgeReal z) 1 := by
  simp only [firstCost, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

theorem firstCost_nonneg (z : ZMod n → ℂ) (l : ZMod n) : 0 ≤ firstCost z l := by
  unfold firstCost power
  split <;> split <;> positivity

theorem mode_upper (hn : 6 ≤ n) (hm : n = 2 * m) (hz : ∀ i, z (i + m) = z i)
    (hK : 0 ≤ K) (hb : ∀ j : ℕ, 3 ≤ j → j + 3 ≤ n →
      b n (j + 1) + b n (n - j + 1) ≤ 2 * K * g n j)
    (hp : ∀ l : ZMod n, 2 ≤ l.val → l.val + 2 ≤ n → Pure z l) (l : ZMod n) :
    modeX z l + modeI z l ≤
      K / 2 * g n l.val * (power (edgeReal z) l + power (edgeImag z) l) + firstCost z l := by
  have h₀ := mul_nonneg (mul_nonneg (div_nonneg hK (by norm_num : (0 : ℝ) ≤ 2))
    (g_nonneg n l.val)) (add_nonneg (power_nonneg (edgeReal z) l) (power_nonneg (edgeImag z) l))
  rcases Nat.even_or_odd l.val with he | ho
  · rw [even_mode_zero hm hz he]
    exact add_nonneg h₀ (firstCost_nonneg z l)
  obtain ⟨k,hk⟩ := ho
  by_cases h : 2 ≤ l.val ∧ l.val + 2 ≤ n
  · have h₁ : 3 ≤ l.val := by omega
    have h₂ : l.val + 3 ≤ n := by omega
    exact le_add_of_le_of_nonneg ((hp l h.1 h.2).interior h₁ h₂ (hb l.val h₁ h₂))
      (firstCost_nonneg z l)
  have hne : l ≠ 0 := by intro e; rw [e, ZMod.val_zero] at hk; omega
  apply le_add_of_nonneg_of_le h₀
  rcases eq_one_or_neg_one hne h with e | e
  · rw [e, firstCost, ite_eq_left rfl]
    exact le_add_of_le_of_nonneg (first_mode hn z) (by unfold power; split <;> positivity)
  · rw [e, modeX_neg, modeI_neg, firstCost, ite_eq_left (rfl : (-1 : ZMod n) = -1)]
    exact le_add_of_nonneg_of_le (by unfold power; split <;> positivity) (first_mode hn z)

theorem energy_upper (hn : 6 ≤ n) (hm : n = 2 * m) (hz : ∀ i, z (i + m) = z i)
    (hK : 0 ≤ K) (hb : ∀ j : ℕ, 3 ≤ j → j + 3 ≤ n →
      b n (j + 1) + b n (n - j + 1) ≤ 2 * K * g n j)
    (hp : ∀ l : ZMod n, 2 ≤ l.val → l.val + 2 ≤ n → Pure z l) :
    energy z ≤ K * (V (edgeReal z) + V (edgeImag z)) + power (edgeReal z) 1 := by
  have h := sum_le_sum (s := univ) fun l _ => mode_upper hn hm hz hK hb hp l
  rw [sum_add_distrib, sum_modeX, sum_modeI, real_add_imag_energy, sum_add_distrib,
    firstCost_sum] at h
  refine h.trans_eq ?_
  unfold V power realList
  simp only [mul_add, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

end Erdos1045.Tail
