module

public import Diameter.GraphSeedOrder

/-!
# Exact closure, centers and contact lengths for a reconstructed list
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Real

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {c : List ℕ} {t : ℕ → ℝ}

def liftAngles (n : ℕ) (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  t (k%n) + (k/n : ℕ) * π

theorem liftAngles_period (t : ℕ → ℝ) (k : ℕ) :
    liftAngles n t (k+n) = liftAngles n t k + π := by
  rw [liftAngles,liftAngles,Nat.add_mod_right,Nat.add_div_right _ (NeZero.pos n),
    Nat.cast_add,Nat.cast_one]
  ring

theorem liftAngles_eq (h₀ : t 0 = 0) (hπ : t n = π) {k : ℕ} (hk : k ≤ n) :
    liftAngles n t k = t k := by
  rcases hk.eq_or_lt with rfl | h
  · simp [liftAngles,h₀,hπ,Nat.div_self (NeZero.pos _)]
  simp [liftAngles,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]

namespace Chart

variable (d : Chart z) (hc : List.ofFn d.c = c)
  (hclose : vertexValue c t c.length = 0)

include hc in
theorem value_block {j i : ℕ} (hj : j < d.h) (hl : d.J j ≤ i) (hu : i < d.J (j+1)) :
    slotValue c t i = vertexValue c t (j+1) - (-1:ℂ)^j * ray (t i) := by
  simp only [slotValue,d.block_eq hc hj hl hu]

include hc in
theorem value_start {j : ℕ} (hj : j < d.h) :
    slotValue c t (d.J j) = vertexValue c t j := by
  rw [d.value_block hc hj le_rfl (d.J_step _ hj),vertexValue_step,
    d.J_eq_take_of_word hc j hj.le,add_sub_cancel_right]

include hc hclose in
theorem value_wrap {j : ℕ} (hj : j ≤ d.h) :
    vertexValue c t (j % d.h) = vertexValue c t j := by
  rcases hj.eq_or_lt with h | h
  · rw [h,Nat.mod_self,← d.word_length hc,hclose]
    simp [vertexValue]
  rw [Nat.mod_eq_of_lt h]

include hc hclose in
theorem value_end (h₀ : t 0 = 0) (hπ : t n = π) {j : ℕ} (hj : j < d.h) :
    vertexValue c t ((j+2) % d.h) =
      vertexValue c t (j+1) - (-1:ℂ)^j * ray (t (d.J (j+1))) := by
  rcases (show j+1 ≤ d.h from hj).eq_or_lt with h | h
  · have hh := d.h_min
    have hm : (j+2) % d.h = 1 := by
      rw [show j+2 = 1+d.h by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have he : Even j := by
      obtain ⟨k,hk⟩ := d.h_odd
      exact ⟨k,by omega⟩
    have hc' : vertexValue c t d.h = 0 := by rw [← d.word_length hc,hclose]
    rw [hm,h,d.J_end,hπ,hc',he.neg_one_pow]
    simp [vertexValue,h₀,ray]
  rw [d.value_wrap hc hclose (j := j+2) h,vertexValue_step c t (j+1),
    d.J_eq_take_of_word hc (j+1) h.le,pow_succ]
  ring

include hc hclose in
theorem centered_length (i j : Fin n) (h : Coeff.centered c i.val j.val = true) :
    ‖slotValue c t i.val - slotValue c t j.val‖ = 1 := by
  obtain ⟨hv,hj⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb,hl,hu⟩ := d.valid_block hc hv
  have hm : (Coeff.block c i.val + 1) % d.h < d.h :=
    Nat.mod_lt _ (by have := d.h_min; omega)
  have je : j.val = d.J ((Coeff.block c i.val + 1) % d.h) := by
    rw [d.J_eq_take_of_word hc _ hm.le]
    simpa only [Coeff.start,d.word_length hc] using (beq_iff_eq.mp hj).symm
  rw [d.value_block hc hb hl hu,je,d.value_start hc hm,d.value_wrap hc hclose hb,
    sub_sub_cancel_left,norm_neg,norm_mul,norm_pow,norm_neg,norm_one,one_pow,norm_ray,one_mul]

include hc hclose in
theorem contact_length (i j : Fin n) (h : Contact c i.val j.val = true) :
    ‖slotValue c t i.val - slotValue c t j.val‖ = 1 := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact d.centered_length hc hclose i j h
  rw [norm_sub_rev]
  exact d.centered_length hc hclose j i h

end Chart

end Erdos1045.Sine
