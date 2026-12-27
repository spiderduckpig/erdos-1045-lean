module

public import Diameter.GraphRelabel
public import Diameter.GraphHub
public import Diameter.GraphSteps
public import Diameter.SaturationFull
public import Diameter.WordEdges
import Diameter.BuildGroup0066

/-! # Diameter graph theorem for local and global maxima -/

@[expose] public section

namespace Erdos1045

open Filter Topology

variable {n : ℕ} {z : Fin n → ℂ} {μ ν : Fin n → Fin n → ℝ}

theorem Equilibrium.eq_of_full (h : Equilibrium z μ) (h' : Equilibrium z ν)
    (hn : 0 < n) (hf : Feasible z) (hi : Function.Injective z)
    (hfull : (diameterEdges z).card = n) : μ = ν := by
  obtain ⟨σ,ho⟩ := exists_boundaryOrder hf hi (diameter_partner_of_full hf hi hfull)
  have he := (diameterEdges_card_comp_perm z σ).trans hfull
  have ht := diameterGraph_thrackle (hf.comp_perm σ) (hi.comp σ.injective) ho
  have hr := Saturation.ratesOnto (hf.comp_perm σ) (hi.comp σ.injective) ht
    (ht.connected_of_full he hn)
  have hμ := (h.comp_perm σ).unique_of_ratesOnto (h'.comp_perm σ) hr
  funext i j
  obtain ⟨a,rfl⟩ := σ.surjective i
  obtain ⟨b,rfl⟩ := σ.surjective j
  exact congrFun (congrFun hμ a) b

/-- Every positive local maximum has precisely as many diameter pairs as
sites. They form an odd cycle with pendant edges, and the unique equilibrium
weights are strictly positive on all of these pairs. -/
theorem saturation_classification (hn : 3 ≤ n) (hf : Feasible z) (hpos : 0 < Δ z)
    (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z) :
    (diameterEdges z).card = n ∧ (diameterGraph z).Connected ∧
      OddCycleWithLeaves (diameterGraph z) ∧
      ∃! weights, Equilibrium z weights ∧ ∀ i j, 0 < weights i j ↔ ‖z i - z j‖ = 2 := by
  obtain ⟨w,hw⟩ := exists_equilibrium (by omega) hf hpos hmax
  obtain ⟨hfull,hp⟩ := saturation hn hf hpos hmax hw
  have hi := Δ_pos_iff.mp hpos
  obtain ⟨hc,hshape⟩ := diameterGraph_of_full (by omega) hf hi hfull
  refine ⟨hfull,hc,hshape,w,⟨hw,?_⟩,?_⟩
  · intro i j
    exact ⟨fun h => hw.positiveGraph_le h,hp i j⟩
  · intro ν hν
    exact hν.1.eq_of_full hw (by omega) hf hi hfull

theorem Optimal.diameter_graph (hz : Optimal z) (hn : 3 ≤ n) :
    (diameterGraph z).Connected ∧ OddCycleWithLeaves (diameterGraph z) :=
  diameterGraph_of_full (by omega) hz.1 hz.injective (hz.diameterEdges_card_any hn)

theorem Optimal.contact_order [NeZero n] (hz : Optimal z) (hn : 3 ≤ n) (ho : BoundaryOrder z) :
    Nonempty (ContactOrder (diameterGraph z) n) :=
  (diameterGraph_thrackle hz.1 hz.injective ho).contactOrder
    (hz.diameterEdges_card hn ho) (hz.diameter_partner (by omega))

theorem Optimal.six_hub {w : Fin 6 → ℂ} (hw : Optimal w) (ho : BoundaryOrder w)
    (hs : ∀ i, ‖w i - w (i+1)‖ < 2) :
    ∃ i, ‖w i - w (i+2)‖ = 2 ∧ ‖w i - w (i+3)‖ = 2 ∧ ‖w i - w (i+4)‖ = 2 :=
  Erdos1045.six_hub (diameterGraph_thrackle hw.1 hw.injective ho)
    (hw.diameterEdges_card (by decide) ho) hs

variable {m : ℕ} [NeZero m] {w : Fin (2*m) → ℂ}

/-- For an even optimum, excluding one offset is equivalent to having a
unique antiperiodic crossing word in the given boundary labeling. -/
theorem Optimal.word_iff_no_long (hw : Optimal w) (hm : 2 ≤ m) (ho : BoundaryOrder w) :
    (∃! s, Word.Anti s ∧ Word.Contacts s w) ↔
      ∀ i j, (j-i).val = m+2 → ‖w i - w j‖ < 2 := by
  have ht := diameterGraph_thrackle hw.1 hw.injective ho
  have hfull := hw.diameterEdges_card (by omega) ho
  constructor
  · rintro ⟨s,⟨_,hs⟩,_⟩ i j he
    have hmatch : ∀ a, ∃ b, (diameterGraph w).Adj a b ∧ (b-a).val = m := by
      intro a
      exact ⟨a+Word.half m,(hs _ _).mpr (.inl rfl),by rw [add_sub_cancel_left,Word.val_half]⟩
    refine lt_of_le_of_ne (hw.1 i j) fun e => ?_
    have f : (diameterGraph w).Adj i j := e
    have h := ht.near_of_matched hm hmatch f.symm
    have hr := Thrackle.offset_rev f.ne
    omega
  · intro h
    have hmatch : ∀ i, ∃ j, (diameterGraph w).Adj i j ∧ (j-i).val = m := by
      by_contra hmiss
      obtain ⟨i,j,e,he⟩ := ht.exists_long_of_not_matched hfull hm hmiss
      exact (h i j he).ne e
    obtain ⟨s,ha,hs⟩ := exists_anti_contacts ht hfull hm hmatch
    exact ⟨s,⟨ha,hs⟩,fun t h' => Word.Contacts.unique hm h'.2 hs⟩

end Erdos1045
