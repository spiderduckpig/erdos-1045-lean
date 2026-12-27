module

public import Diameter.Defs
public import Diameter.TailCenter
import Diameter.BuildGroup0139

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n] {C X v d : ZMod n → ℂ} {P W : ℝ}

theorem signed_ratios (z : ZMod n → ℂ) :
    (∑ p : Pair n, -((ratios z p) ^ 2).re) = imagEnergy z - realEnergy z := by
  rw [← imagSq_ratios, ← realSq_ratios, Frozen.imagSq, Frozen.realSq, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [sq, Complex.mul_re]
  ring

theorem frame_model (hm : n = 2 * m) (hd : ∀ i, d (i + m) = -d i) (hs : Split C X v m) :
    (frame hm hd hs).model = Box.V (radial C) :=
  (signed_ratios X).trans (hs.model hm)

theorem frame_cross (hm : n = 2 * m) (hd : ∀ i, d (i + m) = -d i) (hs : Split C X v m) :
    (frame hm hd hs).cross = 0 := by
  have h (p : Pair n) :
      -((ratios C p) ^ 2).re =
        -((ratios X p) ^ 2).re + -((ratios v p) ^ 2).re - 2 * (ratios X p * ratios v p).re := by
    rw [ratios, hs.chord]
    change -((ratios X p + ratios v p) ^ 2).re = _
    rw [add_sq, Complex.add_re,
      Complex.add_re, mul_assoc, two_mul, Complex.add_re]
    ring
  have he := sum_congr (s₂ := univ) rfl (fun p _ => h p)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, signed_ratios, signed_ratios, signed_ratios,
    hs.total_signed hm, hs.model hm, hs.free_signed hm] at he
  change ∑ p : Pair n, (ratios X p * ratios v p).re = 0
  linarith only [he]

theorem frame_mass (hm : n = 2 * m) (hd : ∀ i, d (i + m) = -d i) (hs : Split C X v m)
    (hn : 128 ≤ n) (hp : P ^ 2 = 2 * ‖first (radial C)‖ ^ 2) :
    Frozen.sizeSq (frame hm hd hs).X ≤ 1.52 * Box.V (radial C) + P ^ 2 / 2 :=
  (sizeSq_ratios X).trans_le (hs.mass_128 hm hn hp)

theorem frame_free (hm : n = 2 * m) (hd : ∀ i, d (i + m) = -d i) (hs : Split C X v m)
    (hw : W ^ 2 = V (edgeReal v)) :
    Frozen.realSq (frame hm hd hs).U = W ^ 2 + Frozen.imagSq (frame hm hd hs).U := by
  change Frozen.realSq (ratios v) = W ^ 2 + Frozen.imagSq (ratios v)
  rw [realSq_ratios, imagSq_ratios, hw, hs.free_signed hm]

theorem frame_free_imag (hm : n = 2 * m) (hd : ∀ i, d (i + m) = -d i) (hs : Split C X v m)
    (hn : 128 ≤ n) (hw : W ^ 2 = V (edgeReal v)) :
    Frozen.imagSq (frame hm hd hs).U ≤ 0.26 * W ^ 2 :=
  (imagSq_ratios v).trans_le (hs.free_imag hm hn hw)

theorem frame_free_peak (hm : n = 2 * m) (hd : ∀ i, d (i + m) = -d i) (hs : Split C X v m)
    (hn : 128 ≤ n) (hW : 0 ≤ W) (hw : W ^ 2 = V (edgeReal v)) (p : Pair n) :
    ‖(frame hm hd hs).U p‖ ≤ 0.653 * W :=
  free_peak hn hm hs.free hs.pure hW hw.ge p.val.1 p.val.2

end Erdos1045.Tail
