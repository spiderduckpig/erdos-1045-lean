module

public import Diameter.GraphCycle
public import Diameter.GraphWord
import Diameter.BuildGroup0064

/-! # Leaves and vertices of degree at least three in even order -/

@[expose] public section

namespace Erdos1045

open Finset

namespace Thrackle

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem odd_core (ht : Thrackle G) (hfull : (edgesUp G).card = n) (hn : 0 < n) :
    Odd (core G).card := by
  obtain ⟨k,_,hsize,_⟩ := ht.ordered_core hfull hn
  exact ⟨k,hsize⟩

theorem even_leaf (ht : Thrackle G) (hfull : (edgesUp G).card = n) (hn : 0 < n)
    (heven : Even n) : ∃ x, x ∉ core G ∧ ∃ b ∈ core G, ∀ y, G.Adj x y ↔ y = b := by
  obtain ⟨k,hk⟩ := ht.odd_core hfull hn
  have hle := card_le_univ (core G)
  rw [Fintype.card_fin] at hle
  obtain ⟨l,hl⟩ := heven
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show (core G).card < (univ : Finset (Fin n)).card by
      rw [card_univ,Fintype.card_fin]; omega)
  exact ⟨x,hx,ht.leaf hfull hx⟩

theorem even_hub (ht : Thrackle G) (hfull : (edgesUp G).card = n) (hn : 0 < n)
    (heven : Even n) : ∃ i, 2 < (partners G univ i).card := by
  obtain ⟨x,hx,i,hi,h⟩ := ht.even_leaf hfull hn heven
  have hx' : x ∈ partners G univ i := mem_partners.mpr ⟨mem_univ _,((h i).mpr rfl).symm⟩
  refine ⟨i,?_⟩
  rw [← ht.core_degree hfull hi]
  exact card_lt_card ⟨partners_subset _ _ _,fun h' => hx (mem_partners.mp (h' hx')).1⟩

theorem hub_of_three_options (ht : Thrackle G) (hfull : (edgesUp G).card = n)
    (hn : 0 < n) (heven : Even n) (a b c : Fin n → Fin n)
    (h : ∀ i j, G.Adj i j → j = a i ∨ j = b i ∨ j = c i) :
    ∃ i, G.Adj i (a i) ∧ G.Adj i (b i) ∧ G.Adj i (c i) := by
  obtain ⟨i,hi⟩ := ht.even_hub hfull hn heven
  have hs : partners G univ i ⊆ {a i,b i,c i} := by
    intro j hj
    simp only [mem_insert,mem_singleton]
    exact h i j (mem_partners.mp hj).2
  have he := eq_of_subset_of_card_le hs (card_le_three.trans hi)
  have hall (j) (hj : j ∈ ({a i,b i,c i} : Finset (Fin n))) : G.Adj i j :=
    (mem_partners.mp (he.symm ▸ hj : j ∈ partners G univ i)).2
  exact ⟨i,hall _ (by simp),hall _ (by simp),hall _ (by simp)⟩

variable {m : ℕ} [NeZero m] {H : SimpleGraph (Fin (2*m))}

theorem matched_hub (ht : Thrackle H) (hfull : (edgesUp H).card = 2*m) (hm : 2 ≤ m)
    (hmatch : ∀ i, ∃ j, H.Adj i j ∧ (j-i).val = m) :
    ∃ i, H.Adj i (i+Word.half m-1) ∧ H.Adj i (i+Word.half m) ∧
      H.Adj i (i+Word.half m+1) := by
  obtain ⟨s,_,hs⟩ := ht.exists_anti_adj hfull hm hmatch
  apply ht.hub_of_three_options hfull (by omega) ⟨m,by omega⟩
    (fun i => i+Word.half m-1) (fun i => i+Word.half m) (fun i => i+Word.half m+1)
  intro i j e
  rcases (hs i j).mp e with h | ⟨_,h⟩ | ⟨_,h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact .inl h

end Thrackle

/-- At six sites, strict side inequalities and the full count force all
three potential long contacts at a common site. -/
theorem six_hub {z : Fin 6 → ℂ} (ht : Thrackle (diameterGraph z))
    (hfull : (diameterEdges z).card = 6) (hs : ∀ i, ‖z i - z (i+1)‖ < 2) :
    ∃ i, ‖z i - z (i+2)‖ = 2 ∧ ‖z i - z (i+3)‖ = 2 ∧ ‖z i - z (i+4)‖ = 2 := by
  refine ht.hub_of_three_options hfull (by decide) ⟨3,rfl⟩
    (fun i => i+2) (fun i => i+3) (fun i => i+4) ?_
  have aux : ∀ i j : Fin 6, i ≠ j → j ≠ i+1 → i ≠ j+1 →
      j = i+2 ∨ j = i+3 ∨ j = i+4 := by decide
  intro i j e
  exact aux i j e.ne (fun h => (hs i).ne (h ▸ diameterGraph_adj.mp e))
    (fun h => (hs j).ne (h ▸ diameterGraph_adj.mp e.symm))

end Erdos1045
