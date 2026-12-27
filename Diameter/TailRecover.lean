module

public import Diameter.Defs
public import Diameter.TailComplete
import Diameter.BuildAfterGraphSpecial

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n] {C X v Y u : ZMod n → ℂ}

theorem split_unique_real (hm : n = 2*m) (hn : 3 ≤ n) (hs : Split C X v m)
    (ht : Split Y Y u m) (hq : edgeImag X = edgeImag Y) :
    edgeReal X = edgeReal Y := by
  have h₁ : hat (realList (edgeReal X)) 1 = hat (realList (edgeReal Y)) 1 := by
    rw [edgeReal_closure (by omega), edgeReal_closure (by omega) Y, hq]
  have h (k : ZMod n) : hat (realList (edgeReal X)) k = hat (realList (edgeReal Y)) k := by
    by_cases hk : k = 1
    · exact hk ▸ h₁
    by_cases hk' : k = -1
    · rw [hk', realList_neg, realList_neg, h₁]
    rw [hs.band hm k hk hk', ht.band hm k hk hk']
  funext i
  apply Complex.ofReal_injective
  change realList (edgeReal X) i = realList (edgeReal Y) i
  rw [← inversion (realList (edgeReal X)) i, ← inversion (realList (edgeReal Y)) i]
  exact sum_congr rfl fun k _ => by rw [h]

theorem free_zero (n m : ℕ) [NeZero n] : Free (0 : ZMod n → ℂ) m := by
  constructor
  · exact fun _ => rfl
  · simp [edgeImag, chord]

theorem complete_self (hm : n = 2*m) (hn : 3 ≤ n) {q : Fin n → ℝ} (hq : AntiField q m) :
    Split (complete n q) (complete n q) 0 m := by
  simpa only [add_zero] using complete_split hm hn hq (free_zero n m)

namespace Split

theorem real_J (hs : Split C X v m) (hm : n = 2*m) (hn : 3 ≤ n) :
    edgeReal X = grid (J n (radial C)) := by
  have hq := anti_radial hm hs.period
  rw [← complete_real hm hn hq]
  apply split_unique_real hm hn hs (complete_self hm hn hq)
  simp only [complete_imag hm hn hq, grid_radial, hs.q, neg_neg]

theorem transverse_eq (hs : Split C X v m) (hm : n = 2*m) (hn : 3 ≤ n) :
    transverse C = J n (radial C) + transverse v := by
  funext i
  rw [Pi.add_apply, transverse, hs.p, hs.real_J hm hn, grid_apply]
  rfl

theorem step_eq (hs : Split C X v m) (hm : n = 2*m) (hn : 3 ≤ n) (i : ZMod n) :
    Spectral.chord X 1 i = step (radial C) i := by
  simp only [step, ← hs.real_J hm hn, grid_radial, hs.q]
  have h₀ := NeZero.ne (n : ℝ)
  apply Complex.ext
  · rw [EvenTrial.stepField_re, edgeReal, mul_div_cancel_left₀ _ h₀]
  · rw [EvenTrial.stepField_im, neg_neg, edgeImag, mul_div_cancel_left₀ _ h₀]

theorem complete_eq (hs : Split C X v m) (hm : n = 2*m) (hn : 3 ≤ n) (i : ZMod n) :
    complete n (radial C) i = X i - X 0 :=
  complete_of_step (hs.step_eq hm hn) i

theorem restore (hs : Split C X v m) (hm : n = 2*m) (hn : 3 ≤ n) (i : ZMod n) :
    C i = complete n (radial C) i + (v i + X 0) := by
  rw [hs.complete_eq hm hn, hs.total i]
  ring

theorem restore_free (hs : Split C X v m) : Free (fun i => v i + X 0) m := by
  constructor
  · intro i
    simp only [hs.free]
  · intro i
    have h := hs.pure i
    simpa only [edgeImag, Spectral.chord, add_sub_add_right_eq_sub] using h

end Split

end Erdos1045.Tail
