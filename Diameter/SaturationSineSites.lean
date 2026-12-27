module

public import Diameter.SaturationSineChart
public import Diameter.SaturationSineRuns
public import Diameter.SaturationSineAngles

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Thrackle Fin.NatCast
open scoped Real

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

omit [NeZero n] in
theorem core_comp_perm (z : Fin n → ℂ) (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ core (diameterGraph (z ∘ τ)) ↔ τ i ∈ core (diameterGraph z) := by
  rw [mem_core,mem_core]
  have he : (partners (diameterGraph (z ∘ τ)) univ i).card =
      (partners (diameterGraph z) univ (τ i)).card := by
    refine card_bij (fun j _ => τ j) ?_ (fun _ _ _ _ e => τ.injective e) ?_
    · intro j hj
      exact mem_partners.mpr ⟨mem_univ _,(mem_partners.mp hj).2⟩
    · intro j hj
      obtain ⟨k,rfl⟩ := τ.surjective j
      exact ⟨k,mem_partners.mpr ⟨mem_univ _,(mem_partners.mp hj).2⟩,rfl⟩
  rw [he]

def normalized (o : ContactOrder (diameterGraph z) n) (i : Fin n) : ℂ :=
  (z i - z (moving o 0)) / vec o 0

theorem normalized_contact (o : ContactOrder (diameterGraph z) n) (k : ℕ) (hk : k ≤ n) :
    normalized o (center o k) - normalized o (moving o k) =
      sign o k * Complex.exp ((angle o k : ℂ) * Complex.I) := by
  rw [← vec_normalized o hk,normalized,normalized,← sub_div,sub_sub_sub_cancel_right]
  by_cases h : stays o k
  · simp [center,moving,sign,h,vec]
  · simp only [center,moving,sign,h,ite_false,neg_one_mul,vec,← neg_div,neg_sub]

namespace Runs

variable {o : ContactOrder (diameterGraph z) n} (b : Runs o)

/-- The initial site of a block is a cycle vertex. -/
def vertex (j : ℕ) : ℂ := normalized o (moving o (b.J j))

theorem vertex_zero : b.vertex 0 = 0 := by simp [vertex,b.J_zero,normalized]

theorem vertex_end : b.vertex b.h = b.vertex 0 := by rw [vertex,vertex,b.moving_end]

theorem vertex_step (j : ℕ) (hj : j < b.h) :
    b.vertex (j+1) = b.vertex j + (-1 : ℂ)^j * Complex.exp ((angle o (b.J j) : ℂ) * Complex.I) := by
  have ht := normalized_contact o _ (b.J_lt_n hj).le
  rw [b.sign_start j hj.le,← (b.following j hj).1] at ht
  exact (sub_eq_iff_eq_add'.mp ht)

theorem slot_site (j k : ℕ) (hj : j < b.h) (hlo : b.J j ≤ k) (hhi : k < b.J (j+1)) :
    normalized o (labels o k) =
    b.vertex (j+1) - (-1 : ℂ)^j * Complex.exp ((angle o k : ℂ) * Complex.I) := by
  have hk : k < n := hhi.trans_le (b.J_le_n hj)
  obtain ⟨hs,hc⟩ := b.within_block j k hj hlo hhi
  have ht := normalized_contact o k hk.le
  rw [hs,hc,b.sign_start j hj.le,← (b.following j hj).1] at ht
  rw [labels_val o k hk,vertex,← ht,sub_sub_cancel]

theorem after_site (j : ℕ) (hj : j < b.h) :
    b.vertex ((j+2) % b.h) = b.vertex (j+1) -
      (-1 : ℂ)^j * Complex.exp ((angle o (b.J (j+1)) : ℂ) * Complex.I) := by
  have ht := normalized_contact o (b.J (j+1)) (b.J_le_n hj)
  rw [b.sign_start _ hj,← b.following_center j hj,pow_succ,mul_neg_one,neg_mul] at ht
  rw [vertex,vertex,sub_eq_add_neg,← ht]
  abel

/-- A full contact order rooted at a nonleaf gives a normalized chart in
the original labeling. -/
def chart (τ : Equiv.Perm (Fin n)) (hf : Feasible z) (ho : BoundaryOrder (z ∘ τ))
    {o : ContactOrder (diameterGraph (z ∘ τ)) n} (b : Runs o) : Chart z where
  toBlocks := b.toBlocks
  σ := (labels o).trans τ
  origin := (z ∘ τ) (moving o 0)
  scale := vec o 0
  scale_norm := norm_vec o 0
  feasible := hf
  t := angle o
  t_zero := angle_zero o
  t_period := angle_period o
  t_step k hk := angle_lt o ho (Nat.lt_succ_self k) hk
  P := b.vertex
  P_zero := b.vertex_zero
  P_end := b.vertex_end
  P_step := b.vertex_step
  slots := b.slot_site
  block_end := b.after_site
  ccw := τ
  boundary := ho
  next j k hj hlo hhi := by
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact b.label_next j k hj hlo hhi
  is_core k hk := by
    simp only [Equiv.trans_apply,← core_comp_perm,labels_val o k hk,moving_core]
    exact b.starts k hk

end Runs

end Erdos1045.Sine
