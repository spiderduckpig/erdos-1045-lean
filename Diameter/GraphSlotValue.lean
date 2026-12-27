module

public import Diameter.GraphSeed
public import Diameter.GraphContact
import Diameter.BuildGroup0342

/-!
# Sites reconstructed from a block word and lifted angles
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {c : List ℕ}

theorem Coeff.valid_of_lt {i : ℕ} (hi : i < c.sum) : Coeff.valid c i = true := by
  unfold valid
  apply decide_eq_true
  simp only [start]
  induction c generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    rw [List.sum_cons] at hi
    by_cases h : i < x
    · simp [block,h]
    obtain ⟨hj,hl,hu⟩ := ih (i := i-x) (by omega)
    rw [block,ite_eq_right h,List.length_cons,List.take_succ_cons,List.take_succ_cons,
      List.sum_cons,List.sum_cons]
    omega

def vertexValue (c : List ℕ) (t : ℕ → ℝ) (j : ℕ) : ℂ :=
  ∑ k ∈ range j, (-1:ℂ)^k * ray (t ((c.take k).sum))

def slotValue (c : List ℕ) (t : ℕ → ℝ) (i : ℕ) : ℂ :=
  let j := Coeff.block c i
  vertexValue c t (j+1) - (-1:ℂ)^j * ray (t i)

theorem vertexValue_step (c : List ℕ) (t : ℕ → ℝ) (j : ℕ) :
    vertexValue c t (j+1) = vertexValue c t j + (-1:ℂ)^j * ray (t ((c.take j).sum)) :=
  sum_range_succ _ _

namespace Seed

variable (s : Seed z c)

theorem P_eq_vertexValue (j : ℕ) (hj : j ≤ c.length) : s.P j = vertexValue c s.t j := by
  induction j with
  | zero => simp [s.P_zero,vertexValue]
  | succ j ih => rw [s.P_step _ hj,vertexValue_step,ih (by omega)]

theorem slotsFn_eq_slotValue (hs : c.sum = n) (i : Fin n) :
    s.slotsFn i = slotValue c s.t i.val := by
  have h := Coeff.valid_of_lt (c := c) (i := i.val) (by rw [hs]; exact i.isLt)
  unfold Coeff.valid at h
  have h := of_decide_eq_true h
  simp only [Coeff.start] at h
  rw [s.slot_eq i h.1 h.2.1 h.2.2,s.P_eq_vertexValue _ h.1]
  rfl

end Seed

namespace Chart

variable (d : Chart z)

theorem block_eq (hc : List.ofFn d.c = c) {i j : ℕ} (hj : j < d.h)
    (hl : d.J j ≤ i) (hu : i < d.J (j+1)) : Coeff.block c i = j := by
  have hi := hu.trans_le (d.J_le_n hj)
  have hv := Coeff.valid_of_lt (c := c) (i := i) (by rw [d.word_sum hc]; exact hi)
  exact (d.locate i hi).unique (d.valid_block hc hv) ⟨hj,hl,hu⟩

theorem slotsFn_eq_slotValue (hc : List.ofFn d.c = c) (i : Fin n) :
    d.slotsFn i = slotValue c d.t i.val := by
  subst c
  have h := d.toSeed.slotsFn_eq_slotValue (d.word_sum rfl) i
  rw [← d.slotsFn_eq_seed d.toSeed rfl (fun _ _ => rfl)] at h
  exact h

end Chart

end Erdos1045.Sine
