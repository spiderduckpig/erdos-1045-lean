module

public import Diameter.GraphPairDefs
public import Diameter.GraphPrefix
public import Diameter.SmallScore

/-!
# Contact identities for a block word
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Chart

open Coeff

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} (d : Chart z) {c : List ℕ}

theorem valid_block (hc : List.ofFn d.c = c) {i : ℕ} (h : valid c i = true) :
    block c i < d.h ∧ d.J (block c i) ≤ i ∧ i < d.J (block c i + 1) := by
  simp only [valid,decide_eq_true_eq,start,d.word_length hc] at h
  rw [d.J_eq_take_of_word hc _ h.1.le,d.J_eq_take_of_word hc _ h.1]
  exact h

theorem centered_sound (hc : List.ofFn d.c = c) (i j : Fin n)
    (h : centered c i.val j.val = true) : ‖d.slotsFn i - d.slotsFn j‖ = 1 := by
  obtain ⟨hv,hj⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb,hl,hu⟩ := d.valid_block hc hv
  have hm : (block c i.val + 1) % d.h < d.h :=
    Nat.mod_lt _ (by have := d.h_min; omega)
  have je : j.val = d.J ((block c i.val + 1) % d.h) := by
    rw [d.J_eq_take_of_word hc _ hm.le]
    simpa only [beq_iff_eq,start,d.word_length hc] using (beq_iff_eq.mp hj).symm
  have hp : d.P ((block c i.val + 1) % d.h) = d.P (block c i.val + 1) := by
    rcases (show block c i.val + 1 ≤ d.h from hb).eq_or_lt with he | he
    · rw [he,Nat.mod_self,d.P_end]
    rw [Nat.mod_eq_of_lt he]
  rw [slotsFn,slotsFn,je,d.site_start _ hm,hp,d.site_eq _ _ hb hl hu,sub_sub_cancel_left,
    norm_neg,norm_mul,norm_pow,norm_neg,norm_one,one_pow,d.norm_u,one_mul]

theorem contact_sound (hc : List.ofFn d.c = c) (i j : Fin n)
    (h : Contact c i.val j.val = true) : ‖d.slotsFn i - d.slotsFn j‖ = 1 := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact d.centered_sound hc i j h
  rw [norm_sub_rev]
  exact d.centered_sound hc j i h

end Erdos1045.Sine.Chart
