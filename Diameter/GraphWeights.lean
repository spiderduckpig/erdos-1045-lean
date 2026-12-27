module

public import Diameter.GraphRegular
public import Mathlib.Tactic.Linarith
import Diameter.BuildAfterIntervalTurn

/-! # Constant weighted degrees in a contact graph of maximum degree two -/

@[expose] public section

namespace Erdos1045.Thrackle

open Finset

variable {n : ℕ} {G : SimpleGraph (Fin n)} {μ : Fin n → Fin n → ℝ}

/-- Equal row sums and positive bridge weights exclude the tree case:
the whole weight at a leaf would exhaust the row sum at its neighbor. -/
theorem full_of_constant_rows (ht : Thrackle G) (hc : G.Connected) (hn : 3 ≤ n)
    (hs : ∀ i j, μ i j = μ j i) (hμ : ∀ i j, 0 ≤ μ i j)
    (hsupp : ∀ i j, ¬ G.Adj i j → μ i j = 0) {r : ℝ}
    (hrow : ∀ i, ∑ j, μ i j = r)
    (hbridge : ∀ i j, G.Adj i j → G.IsBridge s(i,j) → 0 < μ i j) :
    (edgesUp G).card = n := by
  classical
  by_contra h
  have hT := ht.tree_of_not_full hc h
  have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨a,ha⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨b,e,hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp ha
  have hw : μ b a = r := by
    rw [hs b a, ← hrow a, sum_eq_single_of_mem b (mem_univ _)]
    intro j _ hj
    exact hsupp a j (fun h => hj (hu _ h))
  have hz : (∑ j ∈ univ.erase a, μ b j) = 0 := by
    have h' := sum_erase_add univ (μ b) (mem_univ a)
    rw [hrow,hw] at h'
    exact add_right_cancel (h'.trans (zero_add r).symm)
  have hb : ∀ j, G.Adj b j → j = a := by
    intro j f
    by_contra hja
    have hp := hbridge b j f (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic f)
    exact hp.ne' ((sum_eq_zero_iff_of_nonneg (fun j _ => hμ b j)).mp hz j
      (mem_erase.mpr ⟨hja,mem_univ _⟩))
  have hsmall : (univ : Finset (Fin n)) ⊆ {a,b} := by
    intro x hx
    clear hx
    rw [mem_insert,mem_singleton]
    have hr := (SimpleGraph.reachable_iff_reflTransGen (G := G) a x).mp (hc a x)
    induction hr with
    | refl => exact Or.inl rfl
    | tail _ f ih =>
      rcases ih with rfl | rfl
      · exact Or.inr (hu _ f)
      · exact Or.inl (hb _ f)
  have hle := (card_le_card hsmall).trans card_le_two
  rw [card_univ,Fintype.card_fin] at hle
  omega

/-- Each edge of a two-regular thrackle has half the common row sum. -/
theorem weight_eq_half [NeZero n] (ht : Thrackle G)
    (hreg : ∀ i, (partners G univ i).card = 2)
    (hs : ∀ i j, μ i j = μ j i) (hsupp : ∀ i j, ¬ G.Adj i j → μ i j = 0)
    {r : ℝ} (hrow : ∀ i, ∑ j, μ i j = r)
    (i j : Fin n) (e : G.Adj i j) : μ i j = r / 2 := by
  obtain ⟨k,_,hsize,hshape⟩ := ht.regular_shape hreg
  have h : ∀ a b, G.Adj a b → (b-a).val = k → μ a b = r / 2 := by
    intro a b f hf
    have hmin : ∀ u v, G.Adj u v → (b-a).val ≤ (v-u).val := by
      intro u v g
      have h := (hshape u v).mp g
      omega
    have hc := ht.min_weighted_cut f hmin hs hsupp
    have h₁ : (arc a b).card = k+1 := by rw [arc_card,hf]
    have h₂ : (arc a b)ᶜ.card = k := by
      rw [card_compl,Fintype.card_fin,h₁]
      omega
    simp_rw [hrow,sum_const,nsmul_eq_mul,h₁,h₂,Nat.cast_add,Nat.cast_one] at hc
    linarith
  rcases (hshape i j).mp e with he | he
  · exact h i j e he
  · have hr := offset_rev e.ne
    rw [hs i j]
    exact h j i e.symm (by omega)

theorem full_positive [DecidableRel G.Adj] (ht : Thrackle G)
    (hc : G.Connected) (hn : 3 ≤ n) (hdeg : ∀ i, G.degree i ≤ 2)
    {μ : Fin n → Fin n → ℝ} (hs : ∀ i j, μ i j = μ j i)
    (hμ : ∀ i j, 0 ≤ μ i j) (hsupp : ∀ i j, ¬ G.Adj i j → μ i j = 0)
    (hrow : ∀ i, ∑ j, μ i j = (n : ℝ) - 1)
    (hbridge : ∀ i j, G.Adj i j → G.IsBridge s(i,j) → 0 < μ i j) :
    (edgesUp G).card = n ∧ ∀ i j, G.Adj i j → 0 < μ i j := by
  have hz : NeZero n := ⟨by omega⟩
  have hfull := ht.full_of_constant_rows hc hn hs hμ hsupp hrow hbridge
  have hsum : ∑ i, G.degree i = ∑ _i : Fin n, (2 : ℕ) := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, ← edgesUp_card_edgeFinset, hfull]
    simp [mul_comm]
  have hreg (i : Fin n) : (partners G univ i).card = 2 := by
    rw [show partners G univ i = G.neighborFinset i by ext; simp,
      SimpleGraph.card_neighborFinset_eq_degree]
    exact (sum_eq_sum_iff_of_le (fun j _ => hdeg j)).mp hsum i (mem_univ _)
  refine ⟨hfull, fun i j e => ?_⟩
  rw [ht.weight_eq_half hreg hs hsupp hrow i j e]
  have hr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

end Erdos1045.Thrackle
