module

public import Diameter.GraphCycle
public import Diameter.GraphConvex
import Diameter.BuildAfterWordPeriods

/-!
# Diameter graphs under arbitrary labeling

The edge bound only needs the sites that actually have partners. Full
count therefore forces all sites into the boundary order.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

open Finset SimpleGraph

variable {n : ℕ} {z : Fin n → ℂ}

/-- An induced odd cycle and a unique neighbor on that cycle for every
vertex outside it. -/
def OddCycleWithLeaves {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ l : ℕ, 3 ≤ l ∧ Odd l ∧ ∃ p : cycleGraph l ↪g G,
    ∀ x, x ∉ Set.range p → ∃ i, ∀ y, G.Adj x y ↔ y = p i

theorem OddCycleWithLeaves.map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : OddCycleWithLeaves G) (e : G ≃g H) : OddCycleWithLeaves H := by
  obtain ⟨l,hl,ho,p,hp⟩ := h
  refine ⟨l,hl,ho,e.toEmbedding.comp p,?_⟩
  intro x hx
  obtain ⟨x,rfl⟩ := e.toEquiv.surjective x
  have hx' : x ∉ Set.range p := by
    rintro ⟨i,rfl⟩
    exact hx ⟨i,rfl⟩
  obtain ⟨i,hi⟩ := hp x hx'
  refine ⟨i,fun y => ?_⟩
  obtain ⟨y,rfl⟩ := e.toEquiv.surjective y
  change H.Adj (e x) (e y) ↔ e y = e (p i)
  rw [e.map_adj_iff,e.injective.eq_iff,hi]

theorem Thrackle.shape {G : SimpleGraph (Fin n)} (ht : Thrackle G)
    (hfull : (edgesUp G).card = n) (hn : 0 < n) : OddCycleWithLeaves G := by
  obtain ⟨l,hl,ho,_,p,_,hp⟩ := ht.odd_cycle_leaves hfull hn
  exact ⟨l,hl,ho,p,hp⟩

def diameterGraphIso (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    diameterGraph (z ∘ σ) ≃g diameterGraph z where
  toEquiv := σ
  map_rel_iff' := Iff.rfl

theorem diameterEdges_card_comp_perm (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    (diameterEdges (z ∘ σ)).card = (diameterEdges z).card := by
  unfold diameterEdges
  rw [edgesUp_card,edgesUp_card]
  exact Nat.card_congr (diameterGraphIso z σ).mapEdgeSet

theorem diameterEdges_card_le_of_partners (hf : Feasible z) (hi : Function.Injective z)
    (hp : ∀ i, ∃ j, ‖z i - z j‖ = 2) : (diameterEdges z).card ≤ n := by
  obtain ⟨σ,ho⟩ := exists_boundaryOrder hf hi hp
  rw [← diameterEdges_card_comp_perm z σ]
  exact diameterEdges_card_le (fun i j => hf (σ i) (σ j)) (hi.comp σ.injective) ho

/-- Indices of sites incident to at least one contact. -/
def contactSites (z : Fin n → ℂ) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => ∃ j, ‖z i - z j‖ = 2

@[simp] theorem mem_contactSites {i : Fin n} :
    i ∈ contactSites z ↔ ∃ j, ‖z i - z j‖ = 2 := by
  classical
  simp [contactSites]

/-- No assumption that every site is on the boundary is necessary. -/
theorem diameterEdges_le_contactSites (hf : Feasible z) (hi : Function.Injective z) :
    (diameterEdges z).card ≤ (contactSites z).card := by
  let c := (contactSites z).orderEmbOfFin rfl
  have hc : Set.range c = ↑(contactSites z) := (contactSites z).range_orderEmbOfFin rfl
  have hs : ∀ {i j}, (diameterGraph z).Adj i j → ∃ r, c r = i := by
    intro i j e
    have h : i ∈ Set.range c := by rw [hc]; exact mem_contactSites.mpr ⟨j,e⟩
    exact h
  have hp (i) : ∃ j, ‖(z ∘ c) i - (z ∘ c) j‖ = 2 := by
    obtain ⟨j,hj⟩ := mem_contactSites.mp ((contactSites z).orderEmbOfFin_mem rfl i)
    obtain ⟨r,hr⟩ := hs (diameterGraph_adj.mpr hj).symm
    exact ⟨r,by rw [Function.comp_apply,Function.comp_apply,hr]; exact hj⟩
  have he : (diameterEdges (z ∘ c)).card = (diameterEdges z).card := by
    refine card_bij (fun p _ => (c p.1,c p.2)) ?_ ?_ ?_
    · intro p h
      exact mem_edgesUp.mpr ⟨c.strictMono (mem_edgesUp.mp h).1,(mem_edgesUp.mp h).2⟩
    · intro p _ q _ h
      exact Prod.ext (c.injective (Prod.mk.inj h).1) (c.injective (Prod.mk.inj h).2)
    · rintro ⟨a,b⟩ h
      obtain ⟨hab,e⟩ := mem_edgesUp.mp h
      change (diameterGraph z).Adj a b at e
      change a < b at hab
      obtain ⟨i,rfl⟩ := hs e
      obtain ⟨j,rfl⟩ := hs e.symm
      exact ⟨(i,j),mem_edgesUp.mpr ⟨c.lt_iff_lt.mp hab,e⟩,rfl⟩
  rw [← he]
  exact diameterEdges_card_le_of_partners (fun i j => hf (c i) (c j)) (hi.comp c.injective) hp

theorem diameterEdges_card_le_any (hf : Feasible z) (hi : Function.Injective z) :
    (diameterEdges z).card ≤ n := by
  simpa using (diameterEdges_le_contactSites hf hi).trans (card_le_univ _)

theorem diameter_partner_of_full (hf : Feasible z) (hi : Function.Injective z)
    (hfull : (diameterEdges z).card = n) (i : Fin n) : ∃ j, ‖z i - z j‖ = 2 := by
  have hle := diameterEdges_le_contactSites hf hi
  have h : contactSites z = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ,Fintype.card_fin]; exact hfull.ge.trans hle)
  exact mem_contactSites.mp (by rw [h]; exact mem_univ _)

/-- A full diameter graph is a single odd cycle with pendant edges. -/
theorem diameterGraph_of_full (hn : 0 < n) (hf : Feasible z) (hi : Function.Injective z)
    (hfull : (diameterEdges z).card = n) :
    (diameterGraph z).Connected ∧ OddCycleWithLeaves (diameterGraph z) := by
  obtain ⟨σ,ho⟩ := exists_boundaryOrder hf hi (diameter_partner_of_full hf hi hfull)
  have ht := diameterGraph_thrackle (fun i j => hf (σ i) (σ j)) (hi.comp σ.injective) ho
  have he := (diameterEdges_card_comp_perm z σ).trans hfull
  exact ⟨(diameterGraphIso z σ).connected_iff.mp (ht.connected_of_full he hn),
    (ht.shape he hn).map (diameterGraphIso z σ)⟩

end Erdos1045
