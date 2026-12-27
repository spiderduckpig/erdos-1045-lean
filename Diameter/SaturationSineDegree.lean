module

public import Diameter.GraphVertices

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Chart

open Finset Fin.NatCast Thrackle
open scoped Classical

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} (d : Chart z)

theorem slot_adj (j k : ℕ) (hj : j < d.h) (hl : d.J j ≤ k) (hu : k < d.J (j+1)) :
    (diameterGraph z).Adj (d.V (j+1)) (d.σ k) := by
  have h : ‖(z (d.V (j+1)) - d.origin) / d.scale - d.site k‖ = 1 := by
    rw [d.V_normalized hj,d.site_eq j k hj hl hu,sub_sub_cancel,norm_mul,norm_pow,
      norm_neg,norm_one,one_pow,d.norm_u,one_mul]
  rw [site,← sub_div,sub_sub_sub_cancel_right,norm_div,d.scale_norm] at h
  change ‖z (d.V (j+1)) - z (d.σ k)‖ = 2
  linarith

theorem slot_injective {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : d.σ i = d.σ j) : i = j := by
  have he := congrArg Fin.val (d.σ.injective h)
  rwa [Fin.val_cast_of_lt hi,Fin.val_cast_of_lt hj] at he

theorem centers_injective : Function.Injective (fun j : Fin d.h => d.V (j.val+1)) := by
  intro i j hij
  have hh := d.h_min
  have hi : (i.val+1) % d.h < d.h := Nat.mod_lt _ (by omega)
  have hj : (j.val+1) % d.h < d.h := Nat.mod_lt _ (by omega)
  have h := d.slot_injective (d.J_lt_n hi) (d.J_lt_n hj) hij
  have he : (i.val+1) % d.h = (j.val+1) % d.h := by
    rcases lt_trichotomy ((i.val+1) % d.h) ((j.val+1) % d.h) with h'|h'|h'
    · exact ((d.J_lt h' hj.le).ne h).elim
    · exact h'
    · exact ((d.J_lt h' hi.le).ne h.symm).elim
  have hm (k : Fin d.h) : (k.val+1) % d.h = if k.val+1 = d.h then 0 else k.val+1 := by
    split
    next h => rw [h,Nat.mod_self]
    next h => rw [Nat.mod_eq_of_lt (by omega)]
  rw [hm,hm] at he
  apply Fin.ext
  split_ifs at he <;> omega

def blockSites (j : Fin d.h) : Finset (Fin n) :=
  (Ico (d.J j.val) (d.J (j.val+1))).image (fun k : ℕ => d.σ k)

theorem blockSites_card (j : Fin d.h) : (d.blockSites j).card = d.c j := by
  have h := d.J_le_n j.isLt
  rw [blockSites,card_image_of_injOn,Nat.card_Ico]
  · rfl
  intro i hi k hk he
  exact d.slot_injective ((mem_Ico.mp hi).2.trans_le h) ((mem_Ico.mp hk).2.trans_le h) he

theorem following_notMem (j : Fin d.h) : d.V (j.val+2) ∉ d.blockSites j := by
  intro h
  obtain ⟨k,hk,he⟩ := mem_image.mp h
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  have hh := d.h_min
  have hm : (j.val+2) % d.h < d.h := Nat.mod_lt _ (by omega)
  have hv := d.slot_injective (hu.trans_le (d.J_le_n j.isLt)) (d.J_lt_n hm) he
  have hne : (j.val+2) % d.h ≠ j.val := by
    by_cases hj : j.val+2 < d.h
    · rw [Nat.mod_eq_of_lt hj]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  rcases lt_or_gt_of_ne hne with h'|h'
  · exact (d.J_lt h' j.isLt.le).not_ge (hv ▸ hl)
  · exact hu.not_ge (hv.symm ▸ d.J_le h' hm.le)

theorem center_subset (j : Fin d.h) :
    insert (d.V (j.val+2)) (d.blockSites j) ⊆
      (diameterGraph z).neighborFinset (d.V (j.val+1)) := by
  intro i hi
  rw [SimpleGraph.mem_neighborFinset]
  rcases mem_insert.mp hi with h|h
  · rw [h]
    exact d.V_adj (j.val+1)
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  exact d.slot_adj _ k j.isLt (mem_Ico.mp hk).1 (mem_Ico.mp hk).2

theorem center_lower (j : Fin d.h) :
    d.c j + 1 ≤ ((diameterGraph z).neighborFinset (d.V (j.val+1))).card := by
  have he := card_le_card (d.center_subset j)
  rwa [card_insert_of_notMem (d.following_notMem j),d.blockSites_card] at he

include d in
theorem site_lower (i : Fin n) : 1 ≤ ((diameterGraph z).neighborFinset i).card := by
  obtain ⟨k,rfl⟩ := d.σ.surjective i
  obtain ⟨j,⟨hj,ha,hb⟩,_⟩ := d.locate _ k.isLt
  have he := (d.slot_adj j _ hj ha hb).symm
  rw [Fin.cast_val_eq_self] at he
  exact card_pos.mpr ⟨_,(SimpleGraph.mem_neighborFinset _ _ _).mpr he⟩

/-- The cycle center of block j sees its c consecutive sites and one
additional cycle neighbor. The total degree leaves no room for extras. -/
theorem V_degree (hfull : (diameterEdges z).card = n) (j : Fin d.h) :
    ((diameterGraph z).neighborFinset (d.V (j.val+1))).card = d.c j + 1 := by
  let f (i : Fin n) := (∑ k : Fin d.h, if d.V (k.val+1) = i then d.c k else 0) + 1
  have hV (k : Fin d.h) : f (d.V (k.val+1)) = d.c k + 1 := by
    unfold f
    rw [sum_eq_single k]
    · simp
    · intro i _ hi
      exact ite_eq_right (fun h => hi (d.centers_injective h))
    · simp
  have hle (i : Fin n) : f i ≤ ((diameterGraph z).neighborFinset i).card := by
    by_cases h : ∃ k : Fin d.h, d.V (k.val+1) = i
    · obtain ⟨k,rfl⟩ := h
      rw [hV]
      exact d.center_lower k
    · unfold f
      rw [sum_eq_zero (fun k _ => ite_eq_right (fun e => h ⟨k,e⟩)),zero_add]
      exact d.site_lower i
  have he : (∑ i, f i) = ∑ i, ((diameterGraph z).neighborFinset i).card := by
    unfold f
    rw [sum_add_distrib,sum_comm]
    simp only [sum_ite_eq,mem_univ,ite_true,d.sum_c,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one,SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.sum_degrees_eq_twice_card_edges,← edgesUp_card_edgeFinset]
    change n+n = 2*(diameterEdges z).card
    rw [hfull,two_mul]
  exact ((sum_eq_sum_iff_of_le (fun i _ => hle i)).mp he _ (mem_univ _)).symm.trans (hV j)

theorem V_neighbors (hfull : (diameterEdges z).card = n) (j : Fin d.h) :
    (diameterGraph z).neighborFinset (d.V (j.val+1)) =
      insert (d.V (j.val+2)) (d.blockSites j) := by
  symm
  apply eq_of_subset_of_card_le (d.center_subset j)
  rw [d.V_degree hfull j,card_insert_of_notMem (d.following_notMem j),d.blockSites_card]

end Erdos1045.Sine.Chart
