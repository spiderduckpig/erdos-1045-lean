module

public import Diameter.Defs
public import Diameter.TailJ

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n] {C X v : ZMod n → ℂ} {q : Fin n → ℝ}

def step (q : Fin n → ℝ) (i : ZMod n) :=
  EvenTrial.stepField n (grid (J n q) i) (grid q i)

def increment (q : Fin n → ℝ) (i : ZMod n) := step q i * (w (i+1) - w i)

theorem increment_add (q r : Fin n → ℝ) (i : ZMod n) :
    increment (q + r) i = increment q i + increment r i := by
  simp only [increment, step, grid, map_add, Pi.add_apply, EvenTrial.stepField, Complex.ofReal_add]
  ring

theorem increment_smul (a : ℝ) (q : Fin n → ℝ) (i : ZMod n) :
    increment (a • q) i = a • increment q i := by
  simp only [increment, step, grid, map_smul, Pi.smul_apply, smul_eq_mul, EvenTrial.stepField,
    Complex.ofReal_mul, Complex.real_smul]
  ring

def completeLin (n : ℕ) [NeZero n] : (Fin n → ℝ) →ₗ[ℝ] (ZMod n → ℂ) where
  toFun q i := ∑ j ∈ range i.val, increment q (j : ZMod n)
  map_add' q r := by
    funext i
    simp only [increment_add, sum_add_distrib, Pi.add_apply]
  map_smul' a q := by
    funext i
    simp only [increment_smul, ← smul_sum, Pi.smul_apply, RingHom.id_apply]

def complete (n : ℕ) [NeZero n] : (Fin n → ℝ) →L[ℝ] (ZMod n → ℂ) :=
  LinearMap.toContinuousLinearMap (completeLin n)

theorem complete_apply (q : Fin n → ℝ) (i : ZMod n) :
    complete n q i = ∑ j ∈ range i.val, increment q (j : ZMod n) := rfl

@[simp] theorem complete_zero (q : Fin n → ℝ) : complete n q 0 = 0 := by
  rw [complete_apply, ZMod.val_zero, range_zero, sum_empty]

theorem complete_of_step (he : ∀ i, chord X 1 i = step q i) (i : ZMod n) :
    complete n q i = X i - X 0 := by
  rw [complete_apply]
  simp only [increment, ← he, chord_mul]
  simpa only [Nat.cast_succ, Nat.cast_zero, ZMod.natCast_zmod_val] using
    sum_range_sub (fun j : ℕ => X (j : ZMod n)) i.val

def AntiField (q : Fin n → ℝ) (m : ℕ) : Prop :=
  ∀ i : ZMod n, grid q (i+m) = -grid q i

theorem anti_radial (hm : n = 2*m) (hc : ∀ i, C (i+m) = C i) : AntiField (radial C) m := by
  intro i
  simp only [grid_radial, edgeImag_shift hm hc]

theorem completion (hm : n = 2*m) (hn : 3 ≤ n) (hq : AntiField q m) :
    (∀ i, complete n q (i+m) = complete n q i) ∧
      ∀ i, chord (complete n q) 1 i = step q i := by
  obtain ⟨x,hx,_,h⟩ := EvenTrial.exists_center hm hn (grid q) hq
  have he : ∀ i, chord x 1 i = step q i := fun i => by rw [step, grid_J, h]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [complete_of_step he, complete_of_step he, hx]
  · rw [chord, complete_of_step he, complete_of_step he, sub_sub_sub_cancel_right]
    exact he i

theorem complete_real (hm : n = 2*m) (hn : 3 ≤ n) (hq : AntiField q m) :
    edgeReal (complete n q) = grid (J n q) := by
  funext i
  rw [edgeReal, (completion hm hn hq).2, step, EvenTrial.stepField_re,
    mul_div_cancel₀ _ (NeZero.ne (n : ℝ))]

theorem complete_imag (hm : n = 2*m) (hn : 3 ≤ n) (hq : AntiField q m) :
    edgeImag (complete n q) = fun i => -grid q i := by
  funext i
  rw [edgeImag, (completion hm hn hq).2, step, EvenTrial.stepField_im,
    mul_div_cancel₀ _ (NeZero.ne (n : ℝ))]

theorem complete_radial (hm : n = 2*m) (hn : 3 ≤ n) (hq : AntiField q m) :
    radial (complete n q) = q := by
  funext i
  simp only [radial, complete_imag hm hn hq, grid_apply, neg_neg]

theorem complete_transverse (hm : n = 2*m) (hn : 3 ≤ n) (hq : AntiField q m) :
    transverse (complete n q) = J n q := by
  funext i
  rw [transverse, complete_real hm hn hq, grid_apply]

theorem complete_split (hm : n = 2*m) (hn : 3 ≤ n) (hq : AntiField q m) (hv : Free v m) :
    Split (complete n q + v) (complete n q) v m := by
  refine ⟨(completion hm hn hq).1, hv.1, fun _ => rfl, ?_, hv.2⟩
  rw [complete_real hm hn hq]
  exact J_interior q

theorem complete_add_radial (hm : n = 2*m) (hn : 3 ≤ n) (hq : AntiField q m)
    (hv : Free v m) : radial (complete n q + v) = q := by
  have h := complete_split hm hn hq hv
  funext i
  rw [radial, h.q, ← radial, complete_radial hm hn hq]

theorem complete_add_transverse (hm : n = 2*m) (hn : 3 ≤ n) (hq : AntiField q m)
    (hv : Free v m) : transverse (complete n q + v) = J n q + transverse v := by
  have h := complete_split hm hn hq hv
  rw [← complete_transverse hm hn hq]
  funext i
  exact h.p _

end Erdos1045.Tail
