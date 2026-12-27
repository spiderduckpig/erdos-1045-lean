module

public import Diameter.Defs
public import Diameter.EvenTrialCenter

/-!
# A coarse bound for total chord energy

It suffices to improve the uniform multiplier estimate at the single frequency
three. Its conjugate partner and the remaining frequencies need no special price.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Finset Spectral

variable {n m : ℕ}

private theorem b_le_inverse {k : ℕ} (h₀ : 0 < k) (h₁ : k < n) :
    b n k ≤ (n : ℝ) / (k * (n - (k : ℝ))) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (h₀.trans h₁)
  have hd : (0 : ℝ) < n - (k : ℝ) := sub_pos.mpr (by exact_mod_cast h₁)
  have hu := u_pos h₀ h₁
  rw [b, div_le_div_iff₀ (by positivity) (by positivity)]
  have he := (div_le_iff₀ hN).mp (u_lower h₀ h₁)
  nlinarith only [pow_le_pow_left₀ (by positivity) he 2]

theorem b_coarse {k : ℕ} (hn : 128 ≤ n) (hk : 2 ≤ k) (hu : k + 2 ≤ n) :
    b n k ≤ 0.51 := by
  have hN : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hD : (k : ℝ) + 2 ≤ n := by exact_mod_cast hu
  have hd : (0 : ℝ) < n - (k : ℝ) := by linarith
  refine (b_le_inverse (by omega) (by omega)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hN, mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hD)]

theorem b_four (hn : 128 ≤ n) : b n 4 ≤ 0.26 := by
  have hN : (128 : ℝ) ≤ n := by exact_mod_cast hn
  refine (b_le_inverse (by omega) (by omega)).trans ?_
  rw [Nat.cast_ofNat, div_le_iff₀ (by linarith)]
  linarith

variable [NeZero n]

private theorem anti_hat_even {F : ZMod n → ℂ} (hm : n = 2 * m)
    (hF : ∀ i, F (i + (m : ZMod n)) = -F i) {l : ZMod n} (hl : Even l.val) : hat F l = 0 := by
  have he : (m : ZMod n) * l = 0 := by
    conv_lhs => rhs; rw [← ZMod.natCast_zmod_val l]
    obtain ⟨k, hk⟩ := hl
    rw [hk, ← Nat.cast_mul, show m * (k + k) = n * k by rw [hm]; ring,
      Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have ht := hat_translate F m l
  have he' : (fun i => F (i + (m : ZMod n))) = fun i => (-1 : ℂ) * F i := by
    funext i
    rw [hF, neg_one_mul]
  rw [he', hat_const_mul, neg_one_mul, he, w_zero, one_mul] at ht
  exact neg_eq_self.mp ht

private theorem mass_sum (C : ZMod n → ℂ) :
    (∑ l, (n : ℝ) * modeMass C l) = 2 * energy C := by
  rw [← mul_sum, energy_eq_sum, ← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun l => modeMass_eq C l

private theorem mass_le (C F : ZMod n → ℂ) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hF : ∀ i, F (i + (m : ZMod n)) = -F i) (he : ∀ i, chord C 1 i = F i / n)
    (l : ZMod n) :
    (n : ℝ) * modeMass C l ≤ 0.51 * ‖hat F l‖ ^ 2 -
      (if l = 3 then 0.25 * ‖hat F 3‖ ^ 2 else 0) := by
  have hv : (3 : ZMod n).val = 3 := by
    simpa only [Nat.cast_ofNat] using ZMod.val_natCast_of_lt (show 3 < n by omega)
  have hd : chord C 1 = fun i => F i * (n : ℂ)⁻¹ := by
    funext i
    rw [he, div_eq_mul_inv]
  by_cases hl : l.val + 1 < n
  · have heq : (n : ℝ) * modeMass C l = b n (l.val + 1) * ‖hat F l‖ ^ 2 := by
      have hN : (n : ℝ) ≠ 0 := NeZero.ne _
      rw [modeMass_eq_edge C hl, hd, hat_mul_const, norm_mul, norm_inv,
        show ‖(n : ℂ)‖ = (n : ℝ) by simp]
      field_simp
    rw [heq]
    by_cases h₃ : l = 3
    · rw [ite_eq_left h₃, h₃, hv]
      linarith only [mul_le_mul_of_nonneg_right (b_four hn) (sq_nonneg ‖hat F 3‖)]
    rw [ite_eq_right h₃, sub_zero]
    by_cases hmid : 1 ≤ l.val ∧ l.val + 3 ≤ n
    · exact mul_le_mul_of_nonneg_right (b_coarse hn (by omega) (by omega)) (sq_nonneg _)
    have heven : Even l.val := by
      rcases (show l.val = 0 ∨ l.val = 2 * (m - 1) by omega) with hz | hz
      · exact hz.symm ▸ Even.zero
      · exact ⟨m - 1, by omega⟩
    rw [anti_hat_even hm hF heven, norm_zero]
    norm_num
  · have h₁ : l = -1 := by
      apply ZMod.val_injective n
      rw [neg_one_val (by omega)]
      have := l.val_lt
      omega
    have h₃ : l ≠ 3 := by intro h; rw [h, hv] at hl; omega
    rw [ite_eq_right h₃, h₁, modeMass_neg_one, mul_zero, sub_zero]
    positivity

private theorem total_mass_le (C F : ZMod n → ℂ) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hF : ∀ i, F (i + (m : ZMod n)) = -F i) (he : ∀ i, chord C 1 i = F i / n)
    (hs : ∀ i, ‖F i‖ ^ 2 ≤ 0.1 ^ 2 + 1.571 ^ 2) (h₃ : 0.98 ≤ ‖hat F 3‖ ^ 2) :
    energy C ≤ 0.52 := by
  have hN : (0 : ℝ) < n := by positivity
  have hsum : ∑ l, ‖hat F l‖ ^ 2 ≤ 0.1 ^ 2 + 1.571 ^ 2 := by
    apply le_of_mul_le_mul_left _ hN
    rw [← parseval]
    simpa only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => hs i)
  have h := sum_le_sum (s := univ) (fun l _ => mass_le C F hm hn hF he l)
  rw [mass_sum, sum_sub_distrib, ← mul_sum, sum_ite_eq' _ (3 : ZMod n), ite_eq_left (mem_univ _)] at h
  linarith only [h, hsum, h₃]

/-- The first harmonic correction has no signed energy and costs little total energy. -/
theorem center_bounds {C : ZMod n → ℂ} {q : ZMod n → ℝ}
    (hm : n = 2 * m) (hn : 128 ≤ n) (hq : ∀ i, q (i + (m : ZMod n)) = -q i)
    (hs : ∀ i, |q i| ≤ Box.amplitude n) (hp : ∀ i, |transverse q i| ≤ 0.1)
    (h₃ : 0.98 ≤ ‖hat (fun i => (q i : ℂ)) 3‖ ^ 2)
    (hc : hat C 1 = 0) (he : ∀ i, chord C 1 i = stepField n (transverse q i) (q i)) :
    EdgeBound C ∧ imagEnergy C - realEnergy C = V q ∧ energy C ≤ 0.52 := by
  refine ⟨fun i => ⟨_, _, hp i, hs i, he i⟩, ?_, ?_⟩
  · have h := center_energy C (transverse q) q hc
      (fun i => by rw [he, stepField_re]) (fun i => by rw [he, stepField_im])
    rwa [transverse_V, sub_zero] at h
  let F : ZMod n → ℂ := fun i => (transverse q i : ℂ) - q i * Complex.I
  refine total_mass_le C F hm hn ?_ he ?_ ?_
  · intro i
    unfold F
    rw [transverse_shift q hm, hq, Complex.ofReal_neg, Complex.ofReal_neg]
    ring
  · intro i
    have ha := pow_le_pow_left₀ (abs_nonneg _) (hp i) 2
    have hb := pow_le_pow_left₀ (abs_nonneg _) ((hs i).trans (amplitude_bounds hn).2) 2
    rw [sq_abs] at ha hb
    have hF : F i = stepField 1 (transverse q i) (q i) := by simp [stepField, F]
    rw [hF, stepField_sq, Nat.cast_one, one_pow, div_one]
    exact add_le_add ha hb
  · have hv : (3 : ZMod n).val = 3 := by
      simpa only [Nat.cast_ofNat] using ZMod.val_natCast_of_lt (show 3 < n by omega)
    unfold F
    rw [hat_sub, hat_mul_const, transverse_interior q 3 (by omega) (by omega),
      zero_sub, norm_neg, norm_mul, Complex.norm_I, mul_one]
    exact h₃

end Erdos1045.EvenTrial
