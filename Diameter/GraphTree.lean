module

public import Diameter.Graph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Diameter.BuildAfterGraphAcross

/-! # Cuts and discrete primitives on the contact forest -/

@[expose] public section

namespace Erdos1045

variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}

theorem bridge_cut (he : G.IsBridge s(a,b)) (_e : G.Adj a b) :
    ∃ s : Set (Fin n), a ∈ s ∧ b ∉ s ∧
      ∀ i ∈ s, ∀ j ∉ s, G.Adj i j → i = a ∧ j = b := by
  let H := G.deleteEdges {s(a,b)}
  have hb : ¬ H.Reachable a b := SimpleGraph.isBridge_iff.mp he
  refine ⟨{i | H.Reachable a i}, SimpleGraph.Reachable.rfl, hb, ?_⟩
  intro i hi j hj e
  change H.Reachable a i at hi
  have h : s(i,j) = s(a,b) := by
    by_contra hn
    have e' : H.Adj i j := SimpleGraph.deleteEdges_adj.mpr ⟨e,hn⟩
    exact hj (hi.trans e'.reachable)
  exact (Sym2.eq_iff.mp h).resolve_right (fun h' => hb (h'.1 ▸ hi))

theorem acyclic_cut (ht : G.IsAcyclic) (e : G.Adj a b) :
    ∃ s : Set (Fin n), a ∈ s ∧ b ∉ s ∧
      ∀ i ∈ s, ∀ j ∉ s, G.Adj i j → i = a ∧ j = b :=
  bridge_cut (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ht e) e

/-- Prescribe antisymmetric differences on a forest. Every edge contributes
its own value on one side of the cut formed by deleting it. -/
theorem acyclic_primitive {A : Type*} [AddCommGroup A] (ht : G.IsAcyclic)
    (f : Fin n → Fin n → A) (hf : ∀ i j, f i j = -f j i) :
    ∃ g : Fin n → A, ∀ i j, G.Adj i j → g i - g j = f i j := by
  classical
  let side (p : Fin n × Fin n) (i : Fin n) :=
    (G.deleteEdges {s(p.1,p.2)}).Reachable p.1 i
  let g := fun i => ∑ p ∈ edgesUp G, if side p i then f p.1 p.2 else 0
  have h : ∀ i j, i < j → G.Adj i j → g i - g j = f i j := by
    intro i j hij e
    have hp : (i,j) ∈ edgesUp G := mem_edgesUp.mpr ⟨hij,e⟩
    unfold g
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem (i,j) hp]
    · have hi : side (i,j) i := SimpleGraph.Reachable.rfl
      have hj : ¬ side (i,j) j := SimpleGraph.isBridge_iff.mp
        (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ht e)
      rw [ite_eq_left hi, ite_eq_right hj, sub_zero]
    · intro p hm hne
      have hn : s(i,j) ≠ s(p.1,p.2) := by
        intro he
        rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · exact hne (Prod.ext ha.symm hb.symm)
        · have hlt := (mem_edgesUp.mp hm).1
          omega
      have e' : (G.deleteEdges {s(p.1,p.2)}).Adj i j :=
        SimpleGraph.deleteEdges_adj.mpr ⟨e,hn⟩
      have hs : side p i ↔ side p j := ⟨fun h => h.trans e'.reachable,
        fun h => h.trans e'.symm.reachable⟩
      rw [if_congr hs rfl rfl, sub_self]
  refine ⟨g, fun i j e => ?_⟩
  rcases lt_or_gt_of_ne e.ne with hij | hji
  · exact h i j hij e
  · rw [hf i j, ← h j i hji e.symm, neg_sub]

theorem edgesUp_card_edgeFinset (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] :
    (edgesUp G).card = G.edgeFinset.card := by
  refine Finset.card_bij (fun p _ => s(p.1,p.2)) ?_ ?_ ?_
  · intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr (mem_edgesUp.mp hp).2
  · intro p hp q hq he
    rcases Sym2.mk_eq_mk_iff.mp he with h | h
    · exact h
    · have h₁ := (mem_edgesUp.mp hp).1
      have h₂ := (mem_edgesUp.mp hq).1
      subst p
      exact (h₁.not_ge h₂.le).elim
  · rintro ⟨a,b⟩ he
    have e : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
    rcases lt_or_gt_of_ne e.ne with hab | hba
    · exact ⟨(a,b), mem_edgesUp.mpr ⟨hab,e⟩,rfl⟩
    · exact ⟨(b,a), mem_edgesUp.mpr ⟨hba,e.symm⟩,Sym2.eq_swap⟩

theorem edgesUp_card (G : SimpleGraph (Fin n)) :
    (edgesUp G).card = Nat.card G.edgeSet := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, edgesUp_card_edgeFinset]

theorem Thrackle.tree_of_not_full (ht : Thrackle G) (hc : G.Connected)
    (hf : (edgesUp G).card ≠ n) : G.IsTree := by
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc,?_⟩
  have hle := ht.card_le
  have hlo := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin] at hlo ⊢
  rw [← edgesUp_card] at hlo ⊢
  omega

theorem Thrackle.tree_delete_of_not_bridge (ht : Thrackle G) (hc : G.Connected)
    (e : G.Adj a b) (hb : ¬ G.IsBridge s(a,b)) :
    (G.deleteEdges {s(a,b)}).IsTree := by
  classical
  let H := G.deleteEdges {s(a,b)}
  have hc' : H.Connected := hc.preconnected.connected_deleteEdges_of_not_isBridge hb
  have hlt : H.edgeFinset ⊂ G.edgeFinset := by
    refine ⟨fun p hp => ?_, fun h => ?_⟩
    · exact SimpleGraph.mem_edgeFinset.mpr
        (SimpleGraph.edgeSet_mono (G.deleteEdges_le _) (SimpleGraph.mem_edgeFinset.mp hp))
    · have hp := h (show s(a,b) ∈ G.edgeFinset from SimpleGraph.mem_edgeFinset.mpr e)
      have he : H.Adj a b := SimpleGraph.mem_edgeFinset.mp hp
      exact (SimpleGraph.deleteEdges_adj.mp he).2 rfl
  have hle := ht.card_le
  rw [edgesUp_card_edgeFinset] at hle
  have hlt' := (Finset.card_lt_card hlt).trans_le hle
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc',?_⟩
  have hlo := hc'.card_vert_le_card_edgeSet_add_one
  change Nat.card H.edgeSet + 1 = Nat.card (Fin n)
  rw [Nat.card_fin, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hlo ⊢
  omega

end Erdos1045
