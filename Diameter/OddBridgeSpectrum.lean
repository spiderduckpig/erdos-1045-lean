module

public import Diameter.Defs
public import Diameter.OddBridgeEnergy

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase

open Finset Perimeter Spectral
open scoped Real Fin.NatCast

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {R G : ℝ} {ω : ℕ → ℝ}

/-- The spectral tests away from the two first harmonics. The margin G
may be taken to be zero if only a perimeter comparison is needed. -/
structure Spectrum (n : ℕ) (ω : ℕ → ℝ) (G : ℝ) : Prop where
  nonneg : 0 ≤ G
  first : G ≤ H n ω 1
  rest : ∀ l ∈ Icc 2 (n / 2), H n ω l ≤ (H n ω 1 - G) * Q n (n / 2) l

omit [NeZero n] in
theorem spectrum_zero (hH : 0 ≤ H n ω 1)
    (hQ : ∀ l ∈ layers n, H n ω l ≤ H n ω 1 * Q n (n / 2) l) :
    Spectrum n ω 0 := by
  refine ⟨le_rfl, hH, fun l hl ↦ ?_⟩
  rw [sub_zero]
  exact hQ l (mem_layers.mpr ⟨by have := mem_Icc.mp hl; omega, (mem_Icc.mp hl).2⟩)

theorem Spectrum.all (h : Spectrum n ω G) (hn : 2 ≤ n) (l : ZMod n) :
    H n ω l.val ≤ (H n ω 1 - G) * Q n (n / 2) l.val +
      (if l = 1 then G else 0) + (if l = -1 then G else 0) := by
  have hn' := l.val_lt
  have h₁ : 0 ≤ if l = 1 then G else 0 := by split <;> first | exact h.nonneg | exact le_rfl
  have h₂ : 0 ≤ if l = -1 then G else 0 := by split <;> first | exact h.nonneg | exact le_rfl
  have hm : n / 2 ∈ layers n := mem_layers.mpr ⟨by omega, le_rfl⟩
  by_cases h0 : l.val = 0
  · rw [h0, Q_zero, H_zero, mul_zero, zero_add]
    exact add_nonneg h₁ h₂
  by_cases hpos : l.val = 1
  · have he : l = 1 := by rw [← ZMod.natCast_zmod_val l, hpos, Nat.cast_one]
    rw [hpos, Q_one hm, mul_one, ite_eq_left he]
    linarith
  by_cases hneg : n - l.val = 1
  · have he : l = -1 := by
      have he' : l.val + 1 = n := by omega
      have he'' := congrArg (fun k : ℕ ↦ (k : ZMod n)) he'
      exact eq_neg_of_add_eq_zero_left (by simpa using he'' : l + 1 = 0)
    rw [← H_reflect ω hn'.le, ← Q_reflect (n / 2) hn'.le, hneg, Q_one hm, mul_one, ite_eq_left he]
    linarith
  refine le_trans ?_ (le_add_of_nonneg_right h₂)
  refine le_trans ?_ (le_add_of_nonneg_right h₁)
  by_cases hl : l.val ≤ n / 2
  · exact h.rest _ (mem_Icc.mpr ⟨by omega, hl⟩)
  · rw [← H_reflect ω hn'.le, ← Q_reflect (n / 2) hn'.le]
    exact h.rest _ (mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Only the two frequencies 1 and -1 can evade the spectral margin. -/
theorem Spectrum.sum (h : Spectrum n ω G) (hn : 2 ≤ n) (F : ZMod n → ℝ)
    (hF : ∀ l, 0 ≤ F l) :
    (∑ l : ZMod n, H n ω l.val * F l) ≤
       (H n ω 1 - G) * (∑ l : ZMod n, Q n (n / 2) l.val * F l) +
       G * (F 1 + F (-1)) := by
  refine le_trans (sum_le_sum (s := univ) fun l _ ↦
    mul_le_mul_of_nonneg_right (h.all hn l) (hF l)) ?_
  simp only [add_mul, sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul,
    zero_mul, sum_ite_eq', mem_univ, ite_true]
  exact le_of_eq (by ring)

/-- The full spectral inequality at the comparison radius. -/
theorem Spectrum.energy (h : Spectrum n ω G) (hn : 2 ≤ n)
    (hf : Feasible z) (hR : 2 ≤ 2 * R * Real.sin (angle n (n / 2))) :
    (∑ j ∈ layers n, (weight n j - ω j) * (layerEnergy z R j - n)) ≤
      -G * (n - (n : ℝ) / R ^ 2 *
        (‖hat (cyclic z) 1‖ ^ 2 + ‖hat (cyclic z) (-1)‖ ^ 2)) := by
  simp_rw [mul_sub, sum_sub_distrib, ← Finset.sum_mul, ← H_one, residual_energy]
  have h₁ := mul_le_mul_of_nonneg_left (h.sum hn
      (fun l ↦ ‖hat (cyclic z) l‖ ^ 2) (fun _ ↦ sq_nonneg _))
      (by positivity : 0 ≤ (n : ℝ) / R ^ 2)
  have h₂ := mul_le_mul_of_nonneg_left (layerEnergy_last_le hf hR) (sub_nonneg.mpr h.first)
  rw [layerEnergy_eq] at h₂
  linarith only [h₁, h₂]

end Erdos1045.OddCase
