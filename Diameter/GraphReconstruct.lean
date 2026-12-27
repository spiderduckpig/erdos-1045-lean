module

public import Diameter.GraphVertexMap

/-!
# Realizing a closed perturbation as a full chart
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Real Fin.NatCast

variable {n : ℕ} [NeZero n] {z w : Fin n → ℂ} {c : List ℕ} {t : ℕ → ℝ}

namespace Seed

variable (s : Seed w c)

def pointsAt (t : ℕ → ℝ) (i : Fin n) : ℂ :=
  slotValue c t (s.σ.symm i).val * s.scale + s.origin

theorem pointsAt_slot (t : ℕ → ℝ) (i : Fin n) :
    s.pointsAt t (s.σ i) = slotValue c t i.val * s.scale + s.origin := by
  rw [pointsAt,s.σ.symm_apply_apply]

theorem scale_ne : s.scale ≠ 0 := norm_pos_iff.mp (by rw [s.scale_norm]; norm_num)

theorem pointsAt_dist (t : ℕ → ℝ) (i j : Fin n) :
    ‖s.pointsAt t (s.σ i) - s.pointsAt t (s.σ j)‖ =
      ‖slotValue c t i.val - slotValue c t j.val‖ * 2 := by
  rw [s.pointsAt_slot,s.pointsAt_slot,add_sub_add_right_eq_sub,← sub_mul,norm_mul,s.scale_norm]

theorem pointsAt_self (hs : c.sum = n) (hd : s.reflect = false) : s.pointsAt s.t = w := by
  funext i
  obtain ⟨i,rfl⟩ := s.σ.surjective i
  rw [s.pointsAt_slot,← s.slotsFn_eq_slotValue hs,slotsFn,hd]
  simp [s.scale_ne]

end Seed

namespace Chart

variable (d : Chart z) (s : Seed w c)
  (hc : List.ofFn d.c = c) (hclose : vertexValue c t c.length = 0)
  (hl : ∀ i j : Fin n, Contact c i.val j.val = false →
    ‖slotValue c t i.val - slotValue c t j.val‖ < 1)

include hc hclose hl in
theorem pointsAt_contacts (i j : Fin n) :
    ‖s.pointsAt t (s.σ i) - s.pointsAt t (s.σ j)‖ ≤ 2 ∧
    (‖s.pointsAt t (s.σ i) - s.pointsAt t (s.σ j)‖ = 2 ↔ Contact c i.val j.val = true) := by
  rw [s.pointsAt_dist]
  cases he : Contact c i.val j.val with
  | false =>
    have hh := hl i j he
    simp only [Bool.false_eq_true,iff_false]
    constructor <;> linarith
  | true => simp [d.contact_length hc hclose i j he]

include hc hclose hl in
theorem pointsAt_feasible : Feasible (s.pointsAt t) := by
  intro i j
  obtain ⟨i,rfl⟩ := s.σ.surjective i
  obtain ⟨j,rfl⟩ := s.σ.surjective j
  exact (d.pointsAt_contacts s hc hclose hl i j).1

def reconstruct (hc : List.ofFn d.c = c) (ho : SeedOrder c s.σ)
    (hclose : vertexValue c t c.length = 0)
    (hl : ∀ i j : Fin n, Contact c i.val j.val = false →
      ‖slotValue c t i.val - slotValue c t j.val‖ < 1)
    (hb : BoundaryOrder (s.pointsAt t))
    (h₀ : t 0 = 0) (hπ : t n = π) (ht : ∀ k, k < n → t k < t (k+1)) :
    Chart (s.pointsAt t) where
  toBlocks := d.toBlocks
  σ := s.σ
  origin := s.origin
  scale := s.scale
  scale_norm := s.scale_norm
  feasible := d.pointsAt_feasible s hc hclose hl
  t := liftAngles n t
  t_zero := (liftAngles_eq h₀ hπ (Nat.zero_le _)).trans h₀
  t_period := liftAngles_period t
  t_step := by
    intro k hk
    rw [liftAngles_eq h₀ hπ hk.le,liftAngles_eq h₀ hπ hk]
    exact ht k hk
  P := vertexValue c t
  P_zero := by simp [vertexValue]
  P_end := by rw [← d.word_length hc,hclose]; simp [vertexValue]
  P_step := by
    intro j hj
    rw [vertexValue_step,liftAngles_eq h₀ hπ (d.J_lt_n hj).le,
      d.J_eq_take_of_word hc j hj.le]
    rfl
  slots := by
    intro j k hj h₁ h₂
    have hk := h₂.trans_le (d.J_le_n hj)
    rw [s.pointsAt_slot,Fin.val_cast_of_lt hk,add_sub_cancel_right,
      mul_div_cancel_right₀ _ s.scale_ne,liftAngles_eq h₀ hπ hk.le,d.value_block hc hj h₁ h₂]
    rfl
  block_end := by
    intro j hj
    rw [liftAngles_eq h₀ hπ (d.J_le_n hj)]
    exact d.value_end hc hclose h₀ hπ hj
  ccw := Equiv.refl _
  boundary := hb
  next := ho.next d.toBlocks hc
  is_core := ho.is_core d.toBlocks hc (fun i j => (d.pointsAt_contacts s hc hclose hl i j).2)

end Chart

end Erdos1045.Sine
