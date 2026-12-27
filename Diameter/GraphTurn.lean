module

public import Diameter.GraphVertices
public import Diameter.SaturationSineBounds
public import Diameter.SaturationSineSites
import Diameter.BuildAfterMatrixDigitsCheck

/-!
# The oriented pair of cycle neighbors at a block center
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Thrackle Real

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

theorem det_mul_left (a x y : ℂ) :
    planeDet (a*x) (a*y) = ‖a‖^2 * planeDet x y := by
  simp only [planeDet,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem det_exp (x y : ℝ) :
    planeDet (Complex.exp ((x : ℂ) * Complex.I)) (Complex.exp ((y : ℂ) * Complex.I)) =
      sin (y - x) := by
  simp [planeDet,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,sin_sub]
  ring

def Pair (z : Fin n → ℂ) (a b c : Fin n) : Prop :=
  b ∈ partners (diameterGraph z) (core (diameterGraph z)) a ∧
  c ∈ partners (diameterGraph z) (core (diameterGraph z)) a ∧
  0 < orient (z a) (z b) (z c)

namespace Chart

variable (d : Chart z)

theorem V_turn_lt {j : ℕ} (hj : j < d.h) :
    0 < orient (z (d.V (j+1))) (z (d.V j)) (z (d.V (j+2))) := by
  let a := d.scale * -((-1 : ℂ)^j)
  have hne : d.scale ≠ 0 := norm_pos_iff.mp (by rw [d.scale_norm]; norm_num)
  have h₁ : z (d.V j) - z (d.V (j+1)) = a * d.u (d.J j) := by
    have h := d.cycle_step j hj
    rw [← d.V_normalized hj,← d.V_normalized hj.le,← sub_div,sub_sub_sub_cancel_right,
      div_eq_iff hne] at h
    rw [← neg_sub,h]
    unfold a
    ring
  have h₂ : z (d.V (j+2)) - z (d.V (j+1)) = a * d.u (d.J (j+1)) := by
    have h : d.P ((j+2) % d.h) - d.P (j+1) = -((-1 : ℂ)^j * d.u (d.J (j+1))) := by
      rw [d.block_end j hj,u,sub_sub_cancel_left]
    rw [← d.V_eq,← d.V_normalized hj,← sub_div,sub_sub_sub_cancel_right,div_eq_iff hne] at h
    rw [h]
    unfold a
    ring
  have hpos : 0 < ‖a‖ := by simp [a,d.scale_norm]
  rw [orient,h₁,h₂,det_mul_left,u,u,det_exp]
  refine mul_pos (by positivity) (sin_pos_of_pos_of_lt_pi ?_ ?_)
  · exact sub_pos.mpr (d.t_strict (d.J_step _ hj) (d.J_le_n hj))
  linarith only [d.block_angle_le j hj,pi_pos]

theorem V_turn (j : ℕ) :
    0 < orient (z (d.V (j+1))) (z (d.V j)) (z (d.V (j+2))) := by
  have h := d.V_turn_lt (Nat.mod_lt j (by have := d.h_min; omega))
  have he (k : ℕ) : d.V (j % d.h + k) = d.V (j + k) := by
    rw [← d.V_mod (j % d.h + k),Nat.mod_add_mod,d.V_mod]
  rwa [he,he,d.V_mod] at h

theorem V_pair (j : ℕ) : Pair z (d.V (j+1)) (d.V j) (d.V (j+2)) :=
  ⟨mem_partners.mpr ⟨d.V_mem_core _,(d.V_adj j).symm⟩,
    mem_partners.mpr ⟨d.V_mem_core _,d.V_adj (j+1)⟩,d.V_turn j⟩

include d in
theorem neighbor_cap (hi : Function.Injective z) (a : Fin n) :
    (partners (diameterGraph z) (core (diameterGraph z)) a).card ≤ 2 := by
  obtain ⟨i,rfl⟩ := d.ccw.surjective a
  have ht := diameterGraph_thrackle (z := z ∘ d.ccw)
    (fun i j => d.feasible (d.ccw i) (d.ccw j)) (hi.comp d.ccw.injective)
    d.boundary
  refine le_trans (le_of_eq (Eq.symm ?_)) (ht.core_neighbors_le_two i)
  refine card_equiv d.ccw ?_
  intro b
  rw [mem_partners,mem_partners,core_comp_perm]
  rfl

include d in
theorem pair_unique (hi : Function.Injective z) {a b c b' c' : Fin n}
    (h : Pair z a b c) (h' : Pair z a b' c') : b = b' ∧ c = c' := by
  have hne : b ≠ c := by
    rintro rfl
    linarith only [h.2.2,orient_swap (z a) (z b) (z b)]
  have he : ({b,c} : Finset (Fin n)) =
      partners (diameterGraph z) (core (diameterGraph z)) a := by
    apply eq_of_subset_of_card_le
    · exact insert_subset h.1 (singleton_subset_iff.mpr h.2.1)
    simpa [hne] using d.neighbor_cap hi a
  have hb := h'.1
  have hc := h'.2.1
  have hp := h'.2.2
  rw [← he,mem_insert,mem_singleton] at hb hc
  rcases hb with hb | hb <;> rcases hc with hc | hc <;> subst b' <;> subst c'
  · linarith only [hp,orient_swap (z a) (z b) (z b)]
  · exact ⟨rfl,rfl⟩
  · linarith only [hp,h.2.2,orient_swap (z a) (z b) (z c)]
  · linarith only [hp,orient_swap (z a) (z c) (z c)]

end Chart

end Erdos1045.Sine
