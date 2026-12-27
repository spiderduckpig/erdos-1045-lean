module

public import Diameter.SaturationSineDegree
public import Diameter.SaturationSineSkip
public import Diameter.GraphRelabel
public import Diameter.ConeUnique

/-!
# The effect of a perfect matching on a sine chart

Each non-initial site of a block is a leaf, so its partner is forced. At
a cycle center there is room for exactly one incident matching edge.
Recording the chosen cycle edges gives a binary recurrence in block order.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Thrackle Fin.NatCast
open scoped Classical

namespace CycleMatch

def step (b c : ℕ) : ℕ := if b+c ≤ 2 then 2-(b+c) else 3

def test (L : List ℕ) : Bool :=
  decide (L.foldl step 0 = 0 ∨ L.foldl step 1 = 1)

theorem fold {h : ℕ} (c : Fin h → ℕ) (b : ℕ → ℕ)
    (hb : ∀ j : Fin h, c j + b j.val + b (j.val+1) = 2) :
    (List.ofFn c).foldl step (b 0) = b h := by
  induction h generalizing b with
  | zero => simp
  | succ h ih =>
    rw [List.ofFn_succ,List.foldl_cons]
    have hs : step (b 0) (c 0) = b 1 := by
      have he : c 0 + b 0 + b 1 = 2 := hb 0
      unfold step
      split <;> omega
    rw [hs]
    exact ih (fun i => c i.succ) (fun i => b (i+1)) fun i => hb i.succ

theorem test_of_cycle {h : ℕ} (c : Fin h → ℕ) (b : ℕ → ℕ)
    (h₀ : b 0 = 0 ∨ b 0 = 1) (he : b h = b 0)
    (hb : ∀ j : Fin h, c j + b j.val + b (j.val+1) = 2) : test (List.ofFn c) = true := by
  have hf := (fold c b hb).trans he
  rw [test,decide_eq_true_eq]
  rcases h₀ with ha | ha
  · left; rwa [ha] at hf
  right; rwa [ha] at hf

end CycleMatch

namespace Chart

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} (p : Chart z)
  {u : Fin n → Fin n}

include p in
/-- All contacts are present already in the chart. -/
theorem contacts_full : (diameterEdges z).card = n := by
  have hi : Function.Injective z := by
    intro i j he
    apply p.ccw.symm.injective
    apply p.point_injective
    simp only [point,Equiv.apply_symm_apply,he]
  refine le_antisymm (diameterEdges_card_le_any p.feasible hi) ?_
  let f (i : Fin n) := (∑ k : Fin p.h, if p.V (k.val+1) = i then p.c k else 0) + 1
  have hle (i : Fin n) : f i ≤ ((diameterGraph z).neighborFinset i).card := by
    unfold f
    by_cases h : ∃ k : Fin p.h, p.V (k.val+1) = i
    · obtain ⟨k,rfl⟩ := h
      rw [sum_eq_single k]
      · simpa using p.center_lower k
      · intro j _ hj
        exact ite_eq_right (fun he => hj (p.centers_injective he))
      · simp
    rw [sum_eq_zero (fun k _ => ite_eq_right (fun he => h ⟨k,he⟩)),zero_add]
    exact p.site_lower i
  have hs := sum_le_sum (s := univ) (fun i _ => hle i)
  unfold f at hs
  rw [sum_add_distrib,sum_comm] at hs
  simp only [sum_ite_eq,mem_univ,ite_true,p.sum_c,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one,SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.sum_degrees_eq_twice_card_edges,← edgesUp_card_edgeFinset] at hs
  change n+n ≤ 2*(diameterEdges z).card at hs
  omega

theorem interior_forced (hm : Cone.Perfect z u) (j : Fin p.h) (k : ℕ)
    (hl : p.J j.val < k) (hu : k < p.J (j.val+1)) :
    u (p.V (j.val+1)) = p.σ k := by
  have hk := hu.trans_le (p.J_le_n j.isLt)
  have hout : p.σ k ∉ core (diameterGraph z) := by
    intro he
    obtain ⟨i,hi,hik⟩ := (p.is_core k hk).mp he
    rcases le_or_gt i j.val with hij|hij
    · exact hl.not_ge (hik ▸ p.J_le hij j.isLt.le)
    exact hu.not_ge (hik ▸ p.J_le hij hi.le)
  have he : u (p.σ k) = p.V (j.val+1) := by
    by_contra hne
    apply hout
    rw [mem_core]
    exact one_lt_card.mpr ⟨_,mem_partners.mpr ⟨mem_univ _,hm.2 (p.σ k)⟩,
      _,mem_partners.mpr ⟨mem_univ _,(p.slot_adj _ k j.isLt hl.le hu).symm⟩,hne⟩
  rw [← he,hm.1 _]

def chosen (u : Fin n → Fin n) (j : ℕ) : ℕ := if u (p.V j) = p.V (j+1) then 1 else 0

theorem choice_step (hm : Cone.Perfect z u) (j : Fin p.h) :
    p.c j + p.chosen u j.val + p.chosen u (j.val+1) = 2 := by
  let a := p.J j.val
  let b := p.J (j.val+1)
  have hc : p.c j = b - a := rfl
  have hl : a < b := p.J_step _ j.isLt
  have hb : b ≤ n := p.J_le_n j.isLt
  have hs : p.V j.val = p.σ a := by
    rw [V,Nat.mod_eq_of_lt j.isLt]
  have hsite (k : ℕ) (hka : a ≤ k) (hkb : k < b) : p.σ k ∈ p.blockSites j :=
    mem_image.mpr ⟨k,mem_Ico.mpr ⟨hka,hkb⟩,rfl⟩
  have hn : p.V (j.val+2) ≠ p.V j.val := by
    intro he
    apply p.following_notMem j
    rw [he,hs]
    exact hsite a le_rfl hl
  have he : u (p.V j.val) = p.V (j.val+1) ↔ u (p.V (j.val+1)) = p.V j.val := by
    constructor <;> intro h
    · rw [← h,hm.1 _]
    rw [← h,hm.1 _]
  unfold chosen
  simp only [he]
  by_cases h : a+1 < b
  · have hf := p.interior_forced hm j (a+1) (by omega) h
    have hne : ¬ a+2 < b := by
      intro hu
      have hg := p.interior_forced hm j (a+2) (by omega) hu
      have hbad := p.slot_injective (h.trans_le hb) (hu.trans_le hb) (hf.symm.trans hg)
      omega
    have ha : p.σ ((a+1 : ℕ) : Fin n) ≠ p.V j.val := by
      rw [hs]
      intro eq
      have := p.slot_injective (h.trans_le hb) (hl.trans_le hb) eq
      omega
    have hd : p.σ ((a+1 : ℕ) : Fin n) ≠ p.V (j.val+2) := by
      intro eq
      exact p.following_notMem j (eq ▸ hsite (a+1) (by omega) h)
    rw [hf,ite_eq_right ha,ite_eq_right hd]
    omega
  have hm' : u (p.V (j.val+1)) ∈ (diameterGraph z).neighborFinset (p.V (j.val+1)) :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr (hm.2 _)
  rw [p.V_neighbors p.contacts_full,mem_insert] at hm'
  rcases hm' with hu | hu
  · rw [hu,ite_eq_right hn,ite_eq_left rfl]
    omega
  obtain ⟨k,hk,eq⟩ := mem_image.mp hu
  have hk' : a ≤ k ∧ k < b := mem_Ico.mp hk
  have hu' : u (p.V (j.val+1)) = p.V j.val := by
    rw [← eq,hs,show k = a by omega]
  rw [hu',ite_eq_left rfl,ite_eq_right (Ne.symm hn)]
  omega

theorem match_test (hm : ∃ u, Cone.Perfect z u) :
    CycleMatch.test (List.ofFn p.c) = true := by
  obtain ⟨u,hu⟩ := hm
  refine CycleMatch.test_of_cycle _ (p.chosen u) ?_ ?_ (p.choice_step hu)
  · unfold chosen
    split <;> simp
  unfold chosen
  rw [show p.V p.h = p.V 0 by simpa using p.V_period 0,
    Nat.add_comm p.h 1,p.V_period]

end Chart

end Erdos1045.Sine
