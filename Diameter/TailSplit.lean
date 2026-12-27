module

public import Diameter.Defs
public import Diameter.TailTransverse
public import Diameter.EvenTrialCenter
public import Diameter.EvenPairs

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n] {C X v d : ZMod n → ℂ}

theorem exists_split (hm : n = 2 * m) (hn : 3 ≤ n) (hC : ∀ i, C (i + m) = C i) :
    ∃ X v, Split C X v m := by
  let q := fun i => -edgeImag C i
  have hq (i : ZMod n) : q (i + m) = -q i := by
    unfold q
    rw [edgeImag_shift hm hC]
  obtain ⟨X, hX, _, he⟩ := EvenTrial.exists_center hm hn q hq
  have hp : edgeReal X = EvenTrial.transverse q := by
    funext i
    rw [edgeReal, he, EvenTrial.stepField_re, mul_div_cancel₀ _ (NeZero.ne (n : ℝ))]
  have hi : edgeImag X = edgeImag C := by
    funext i
    rw [edgeImag, he, EvenTrial.stepField_im, mul_div_cancel₀ _ (NeZero.ne (n : ℝ))]
    exact neg_neg _
  refine ⟨X, fun i => C i - X i, hX, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hC, hX]
  · intro i
    ring
  · intro l hl hu
    rw [hp]
    exact EvenTrial.transverse_interior q l hl hu
  · intro i
    rw [edgeImag, chord_sub, Complex.sub_im, mul_sub]
    change edgeImag C i - edgeImag X i = 0
    rw [hi, sub_self]

theorem frame_product (hm : n = 2 * m) (hd : ∀ i, d (i + m) = -d i)
    (hs : Split C X v m) (hz : Function.Injective (fun i => d i + C i)) :
    (frame hm hd hs).objective =
      Real.log (Δ ((fun i => d i + C i) ∘ ZMod.finEquiv n) / (n : ℝ) ^ n) :=
  (frame_objective hm hd hs).trans (EvenTrial.log_ratios _ hz)

theorem frame_optimal (hm : n = 2 * m) (hd : ∀ i, d (i + m) = -d i)
    (hs : Split C X v m) (hz : Optimal ((fun i => d i + C i) ∘ ZMod.finEquiv n)) :
    (frame hm hd hs).objective = Real.log (M n / (n : ℝ) ^ n) :=
  (frame_objective hm hd hs).trans (EvenTrial.log_ratios_optimal _ hz)

theorem first_square_of_sqrt {P : ℝ} (h : P = √2 * ‖first (radial C)‖) :
    P ^ 2 = 2 * ‖first (radial C)‖ ^ 2 := by
  rw [h, mul_pow, Real.sq_sqrt (by norm_num)]

end Erdos1045.Tail
