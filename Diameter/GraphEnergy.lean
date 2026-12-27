module

public import Diameter.GraphGrid
import Diameter.BuildGroup0301

/-! # Component energies of the linear force -/

@[expose] public section

noncomputable section

namespace Erdos1045.Radial

open Finset Spectral OddCase Perimeter

variable {n k : ℕ} [NeZero n] {z : Fin n → ℂ} {r : ℝ}

theorem variation_layer (z : Fin n → ℂ) (hk : k ∈ layers n) (i : Fin n) :
    chord (variation z) (k : ZMod n) (ZMod.finEquiv n i) = Cone.ratio z k i - 1 := by
  obtain ⟨hk1,hk2⟩ := mem_layers.mp hk
  unfold variation
  rw [chord_sub,chord_w (cast_ne_zero_of_pos_lt hk1 (by omega)),chord_cyclic]

theorem real_energy (z : Fin n → ℂ) :
    realEnergy (variation z) = ∑ k ∈ layers n, weight n k * Cone.realPart z k := by
  let f (a : ZMod n) := ∑ i, (chord (variation z) a i).re ^ 2
  have hf (a : ZMod n) : f (-a) = f a := by
    unfold f
    rw [← Equiv.sum_comp (Equiv.addRight a)]
    exact sum_congr rfl fun i _ => by rw [show Equiv.addRight a i = i+a from rfl,chord_reverse]
  have h₀ : f 0 = 0 := by simp [f]
  change (∑ a, f a) / 2 = _
  rw [sum_cyclic_layers f hf,h₀,zero_add,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine sum_congr rfl fun k hk => congrArg (weight n k * ·) ?_
  unfold f
  rw [← Equiv.sum_comp (ZMod.finEquiv n).toEquiv]
  refine sum_congr rfl fun i _ => ?_
  change (chord (variation z) (k : ZMod n) (ZMod.finEquiv n i)).re ^ 2 =
      ((Cone.ratio z k i).re - 1)^2
  rw [variation_layer z hk,Complex.sub_re,Complex.one_re]

theorem imag_le {c : ℂ} (hr : ‖c‖ ≤ r) : c.im ^ 2 ≤ 2 * r * (‖c‖ - c.re) := by
  have he : ‖c‖ ^ 2 = c.re * c.re + c.im * c.im := by
    rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith only [he,sq_nonneg (‖c‖-c.re),
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (Complex.re_le_norm c))]

theorem imag_energy (hn : 2 ≤ n) (hr : ∀ i, ‖Cone.ratio z 1 i‖ ≤ r) :
    (n : ℝ) * ∑ i, (chord (variation z) 1 i).im ^ 2 ≤ 2 * Cone.edgeAngle z * r := by
  have hk : 1 ∈ layers n := mem_layers.mpr ⟨by omega,by omega⟩
  rw [← Equiv.sum_comp (ZMod.finEquiv n).toEquiv]
  have hs : ∑ i : Fin n, (chord (variation z) 1 (ZMod.finEquiv n i)).im ^ 2 ≤
      2 * r * Cone.angular z 1 := by
    rw [Cone.angular,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    have he := variation_layer z hk i
    rw [Nat.cast_one] at he
    rw [he,Complex.sub_im,Complex.one_im,sub_zero]
    exact imag_le (hr i)
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (n:ℝ))).trans_eq
    (by rw [Cone.edgeAngle]; ring)

end Erdos1045.Radial
