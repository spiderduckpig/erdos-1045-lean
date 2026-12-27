module

public import Diameter.GraphEval

/-!
# Three-segment chord tests with cyclic lifts
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Chart

open Coeff

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} (d : Chart z) {c : List ℕ}

theorem oriented_sound (hc : List.ofFn d.c = c) (i j : Fin n) (a b e : ℕ)
    (hi : valid c i.val = true) (hj : valid c j.val = true)
    (h : oriented c i.val j.val a b e = true) :
    d.slotsFn i - d.slotsFn j = d.u a - d.u b + d.u e := by
  unfold oriented at h
  have he := d.eval_multiple hc _ h
  rw [d.eval_sub,d.eval_sub,d.eval_slot hc i hi,d.eval_slot hc j hj,
    d.eval_add,d.eval_sub,d.word_sum hc,d.eval_lift,d.eval_lift,d.eval_lift] at he
  exact sub_eq_zero.mp he

theorem cross_sound (hc : List.ofFn d.c = c) (i j : Fin n) (a b e : ℕ)
    (h : Cross c i.val j.val a b e = true) :
    d.slotsFn i - d.slotsFn j = d.u a - d.u b + d.u e ∨
    d.slotsFn j - d.slotsFn i = d.u a - d.u b + d.u e := by
  simp only [Cross,Bool.and_eq_true,Bool.or_eq_true] at h
  rcases h with ⟨⟨hi,hj⟩,h | h⟩
  · exact .inl (d.oriented_sound hc i j a b e hi hj h)
  exact .inr (d.oriented_sound hc j i a b e hj hi h)

end Erdos1045.Sine.Chart
