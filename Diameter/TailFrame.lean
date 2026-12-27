module

public import Diameter.Defs
public import Diameter.TailPairs
public import Diameter.TailMean

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n] {C X v d : ZMod n → ℂ}

def radial (C : ZMod n → ℂ) (i : Fin n) : ℝ :=
  -edgeImag C (ZMod.finEquiv n i)

def transverse (C : ZMod n → ℂ) (i : Fin n) : ℝ :=
  edgeReal C (ZMod.finEquiv n i)

theorem grid_radial (C : ZMod n → ℂ) : grid (radial C) = fun i => -edgeImag C i := by
  funext i
  simp [grid, radial]

theorem grid_transverse (C : ZMod n → ℂ) : grid (transverse C) = edgeReal C := by
  funext i
  simp [grid, transverse]

theorem edgeImag_shift (hm : n = 2 * m) (hv : ∀ i, v (i + m) = v i) (i : ZMod n) :
    edgeImag v (i+m) = -edgeImag v i := by
  rw [edgeImag, edgeImag, chord_shift hm hv, Complex.neg_im, mul_neg]

theorem chord_add (z y : ZMod n → ℂ) (a i : ZMod n) :
    chord (fun j => z j + y j) a i = chord z a i + chord y a i := by
  simp only [chord, ← add_div]
  congr 1
  ring

theorem chord_anti (hm : n = 2 * m) (hd : ∀ i, d (i + m) = -d i) (a i : ZMod n) :
    chord d a (i+m) = chord d a i := by
  rw [chord, add_right_comm i (m : ZMod n), hd, hd, w_add (i+a), w_add i (m : ZMod n),
    w_half hm, mul_neg_one, mul_neg_one, neg_sub_neg, neg_sub_neg,
    ← neg_sub (d (i+a)) (d i), ← neg_sub (w (i+a)) (w i), neg_div_neg_eq, chord]

structure Split (C X v : ZMod n → ℂ) (m : ℕ) : Prop where
  forced : ∀ i, X (i + m) = X i
  free : ∀ i, v (i + m) = v i
  total : ∀ i, C i = X i + v i
  interior : ∀ l : ZMod n, 2 ≤ l.val → l.val + 2 ≤ n →
    hat (realList (edgeReal X)) l = 0
  pure : ∀ i, edgeImag v i = 0

theorem Split.period (hs : Split C X v m) (i : ZMod n) : C (i+m) = C i := by
  rw [hs.total, hs.forced, hs.free, ← hs.total]

theorem Split.chord (hs : Split C X v m) (a i : ZMod n) :
    Spectral.chord C a i = Spectral.chord X a i + Spectral.chord v a i := by
  rw [show C = fun i => X i + v i from funext hs.total, chord_add]

theorem Split.p (hs : Split C X v m) (i : ZMod n) :
    edgeReal C i = edgeReal X i + edgeReal v i := by
  rw [edgeReal, hs.chord, Complex.add_re, mul_add]
  rfl

theorem Split.q (hs : Split C X v m) : edgeImag C = edgeImag X := by
  funext i
  rw [edgeImag, hs.chord, Complex.add_im, mul_add]
  change edgeImag X i + edgeImag v i = edgeImag X i
  rw [hs.pure, add_zero]

def frame (hm : n = 2 * m) (hd : ∀ i, d (i + m) = -d i)
    (hs : Split C X v m) : Frozen.Frame (Pair n) where
  X := ratios X
  Z := ratios (fun i => d i - w i)
  U := ratios v
  flip := pairShift m
  forced := ratios_half hm hs.forced
  angle := fun p => by
    rw [ratios_shift, chord_sub, chord_anti hm hd, ratios, chord_sub,
      chord_w (pair_ne_zero p), chord_w (pair_ne_zero p)]
  free := ratios_half hm hs.free

theorem frame_sum (hm : n = 2 * m) (hd : ∀ i, d (i + m) = -d i)
    (hs : Split C X v m) (p : Pair n) :
    1 + (frame hm hd hs).X p + ((frame hm hd hs).Z p + (frame hm hd hs).U p) =
      ratios (fun i => d i + C i) p := by
  simp only [frame, ratios, chord_sub, chord_w (pair_ne_zero p), chord_add, hs.chord]
  ring

theorem frame_objective (hm : n = 2 * m) (hd : ∀ i, d (i + m) = -d i)
    (hs : Split C X v m) :
    (frame hm hd hs).objective =
      ∑ p : Pair n, 2 * Real.log ‖ratios (fun i => d i + C i) p‖ := by
  simp only [Frozen.Frame.objective, Frozen.Frame.logTerm, frame_sum]

end Erdos1045.Tail
