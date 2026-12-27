module

public import Diameter.Defs
public import Diameter.IntervalFourthDefs
import Diameter.BuildAfterIntervalFourthBound

@[expose] public section

namespace Erdos1045.Filters.ChordFourth

open Spectral
open scoped ComplexConjugate

theorem root_holds (n : ℕ) [NeZero n] (i : ℕ) : (root n i).Holds (w (i : ZMod n)) := by
  have h := CQI.holds_cisPi (2*(i:ℚ)/n) 32
  have he := ZMod.stdAddChar_coe (N := n) (i : ℤ)
  push_cast at h he
  rw [w, he]
  have hp : (2 * Real.pi * Complex.I * (i:ℂ) / n) =
      (((2 * (i : ℝ) / n * Real.pi : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hp]
  push_cast
  exact h

variable {m x i : ℕ} [NeZero m] {a : Input}

theorem Valid.w_near (h : Valid m x a) (hi : i < 2*m) :
    (a.W.get i).Near (w (i : ZMod (2*m))) 1 := by
  have hf := of_decide_eq_true (QI.allN_iff.mp h.2.1 i hi)
  simpa only [Int.cast_one] using hf.sound (root_holds _ _)

omit [NeZero m] in
theorem Valid.q_holds (h : Valid m x a) (i : Fin (2*m)) :
    (q m x i.val).Holds (Box.field (word m x) i) := by
  have hv := (Grid.amp_holds _ h.1).round S (by decide)
  rw [q, Box.field, word_sign]
  split
  · exact hv
  · exact hv.neg

theorem Valid.first_near (h : Valid m x a) :
    a.F.Near (Tail.first (Box.field (word m x))) ((6:ℤ):ℝ) := by
  have hs : (mean m x a).Holds (Tail.first (Box.field (word m x))) := by
    have hi := QI.holds_point (1/((2*m:ℕ):ℚ))
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div ((2*m:ℕ):ℝ)] at hi
    unfold mean Tail.first
    refine CQI.Holds.scale ?_ hi
    apply sumZ_holds
    intro j
    have ht := (h.w_near j.isLt).box.conj.scale (h.q_holds j)
    rw [conj_w, mul_comm ((Box.field (word m x) j:ℝ):ℂ)] at ht
    exact ht
  exact h.2.2.1.sound hs

theorem Valid.step_holds (h : Valid m x a) (hi : i+1 < 2*m) :
    (inc m x a i).Holds (Tail.increment (Box.field (word m x)) (i:ZMod (2*m))) := by
  let j : Fin (2*m) := ⟨i, by omega⟩
  have hi' : i < 2*m := by omega
  have hw := (h.w_near hi').box
  have hn := (h.w_near hi).box
  rw [Nat.cast_add_one] at hn
  have hu := (h.first_near.range.mul hw).2.scale 2
  rw [Rat.cast_ofNat] at hu
  have he : (i : ZMod (2*m)) = ZMod.finEquiv (2*m) j := Tail.finEquiv_cast j
  have hp := hu.scale (1/((2*m:ℕ):ℚ))
  have hq := (h.q_holds j).neg.scale (1/((2*m:ℕ):ℚ))
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div ((2*m:ℕ):ℝ), ← div_eq_inv_mul] at hp hq
  unfold inc Tail.increment
  dsimp only
  refine CQI.Holds.mul ?_ (hn.sub hw)
  rw [Tail.step, he, Tail.grid_apply, Tail.grid_apply, Tail.J_apply, ← he, CQI.Holds,
    EvenTrial.stepField_re, EvenTrial.stepField_im]
  exact ⟨hp, hq⟩

theorem Valid.diff_near (h : Valid m x a) (hi : i+1 < 2*m) :
    (a.C.get (i+1) - a.C.get i).Near (Tail.increment (Box.field (word m x)) (i:ZMod (2*m))) 2 := by
  have hf := of_decide_eq_true (QI.allN_iff.mp h.2.2.2.2.2 i (by omega))
  simpa only [Int.cast_ofNat] using hf.sound (h.step_holds hi)

theorem step_close {t u : ℤ} {p q r : ℝ} (ha : close t p r) (hb : close (u-t) q 2) :
    close u (p+q) (r+2) := by
  unfold close at *
  rw [Int.cast_sub] at hb
  rw [show (p+q) * S - u = (p*S-t) + (q*S-((u:ℝ)-t)) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem Valid.center_near (h : Valid m x a) (hi : i < 2*m) :
    (a.C.get i).Near (Tail.complete (2*m) (Box.field (word m x)) (i:ZMod (2*m))) (2*(i:ℝ)) := by
  rw [Tail.complete_apply, ZMod.val_natCast_of_lt hi]
  induction i with
  | zero =>
    simp [XY.Near, close, h.2.2.2.1, h.2.2.2.2.1]
  | succ i ih =>
    have ha := ih (by omega)
    have hb := h.diff_near hi
    rw [Finset.sum_range_succ, Nat.cast_succ, mul_add, mul_one, XY.Near, Complex.add_re,
      Complex.add_im]
    exact ⟨step_close ha.1 hb.1, step_close ha.2 hb.2⟩

end Erdos1045.Filters.ChordFourth
