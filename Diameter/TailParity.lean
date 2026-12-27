module

public import Diameter.Defs
public import Diameter.TailDelta
public import Diameter.TailEnergyDerivative

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n] {θ q : Fin n → ℝ} {v u : ZMod n → ℂ}

theorem Free.add (hv : Free v m) (hu : Free u m) : Free (v+u) m := by
  constructor
  · intro i
    simp only [Pi.add_apply, hv.1, hu.1]
  · intro i
    change edgeImag (fun j => v j + u j) i = 0
    rw [edgeImag, chord_add, Complex.add_im, mul_add]
    change edgeImag v i + edgeImag u i = 0
    rw [hv.2, hu.2, add_zero]

theorem Free.smul (hv : Free v m) (a : ℝ) : Free (a • v) m := by
  constructor
  · intro i
    simp only [Pi.smul_apply, hv.1]
  · intro i
    have he : chord (a • v) 1 i = (a : ℂ) * chord v 1 i := by
      simp only [chord, Pi.smul_apply, Complex.real_smul, ← mul_sub, mul_div_assoc]
    rw [edgeImag, he, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, mul_left_comm]
    exact mul_eq_zero_of_right a (hv.2 i)

theorem Free.transverse_value (hv : Free v m) (hm : n = 2*m) :
    Box.V (transverse v) = V (edgeReal v) := by
  subst n
  let _ : NeZero m := ⟨by have := NeZero.pos (2*m); omega⟩
  have h (i : Fin (2*m)) : transverse v (i + Word.half m) = -transverse v i := by
    rw [transverse, transverse, map_add, ← finEquiv_cast (Word.half m), Word.val_half,
      edgeReal_shift rfl hv.1]
  rw [Box.V_eq_spectral h]
  change V (grid (transverse v)) = _
  rw [grid_transverse]

open scoped Fin.CommRing

def Half (θ : Fin n → ℝ) (m : ℕ) : Prop := ∀ i, θ (i + (m : Fin n)) = θ i

def Invariant (A : Pair n → ℂ) (m : ℕ) : Prop :=
  ∀ i, A (pairShift m i) = A i

theorem Half.line {η : Fin n → ℝ} (hθ : Half θ m) (hη : Half η m) (t : ℝ) :
    Half (θ + t • η) m := by
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, hθ i, hη i]

theorem Half.angular (hθ : Half θ m) (hm : n = 2*m) : Invariant (Tail.angular θ) m := by
  let d := fun i : ZMod n => w i * Complex.exp (((grid θ i : ℝ) : ℂ) * Complex.I)
  have hd (i : ZMod n) : d (i+m) = -d i := by
    have hh : grid θ (i+m) = grid θ i := by
      rw [grid, grid, map_add, map_natCast]
      exact hθ _
    unfold d
    rw [hh, w_add, w_half hm, mul_neg_one, neg_mul]
  intro p
  change ratios (fun i => d i - w i) (pairShift m p) = ratios (fun i => d i - w i) p
  rw [ratios_shift, ratios, chord_sub, chord_sub, chord_anti hm hd, chord_w (pair_ne_zero p),
    chord_w (pair_ne_zero p)]

theorem paired_sum (t : ZMod n) (f g : Pair n → ℝ)
    (h : ∀ i, f i + f (pairShift t i) = 2 * g i) : ∑ i, f i = ∑ i, g i := by
  have he := sum_congr (s₂ := univ) rfl fun i _ => h i
  rw [sum_add_distrib, Equiv.sum_comp (pairShift t) f, ← mul_sum] at he
  linarith only [he]

theorem size_even_odd {A : Pair n → ℂ} (hA : Invariant A m)
    (hm : n = 2*m) (hv : ∀ i, v (i+m) = v i) :
    Frozen.sizeSq (A + ratios v) = Frozen.sizeSq A + energy v := by
  rw [← sizeSq_ratios, Frozen.sizeSq, Frozen.sizeSq, Frozen.sizeSq, ← sum_add_distrib]
  refine paired_sum m _ _ fun p => ?_
  simp only [Pi.add_apply, hA p, ratios_half hm hv, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
  ring

theorem poly_even_odd {A : Pair n → ℂ} (hA : Invariant A m)
    (hm : n = 2*m) (hv : ∀ i, v (i+m) = v i) :
    poly (A + ratios v) = poly A + (imagEnergy v - realEnergy v) := by
  rw [← signed_ratios, poly, poly, ← sum_add_distrib]
  refine paired_sum m _ _ fun p => ?_
  simp only [Pi.add_apply, hA p, ratios_half hm hv, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, sq, Complex.mul_re]
  ring

theorem poly_delta (hm : n = 2*m) (hn : 3 ≤ n) (hθ : Half θ m)
    (hq : AntiField q m) (hv : Free v m) :
    poly (delta θ q v) = poly (angular θ) + (Box.V q - Box.V (transverse v)) := by
  have hs := complete_split hm hn hq hv
  rw [delta, ← ratios_add, poly_even_odd (hθ.angular hm) hm hs.period, hs.total_signed hm,
    complete_add_radial hm hn hq hv, hv.transverse_value hm]

end Erdos1045.Tail
