module

public import Diameter.GraphTransitions
public import Diameter.GraphSums
public import Diameter.GraphStar
public import Diameter.GraphConvex
public import Diameter.SaturationWeights

/-! # Ordering the positive contacts of an equilibrium -/

@[expose] public section

noncomputable section

namespace Erdos1045

variable {n : ℕ} {z : Fin n → ℂ} {μ : Fin n → Fin n → ℝ}

theorem Thrackle.mono {G H : SimpleGraph (Fin n)} (ht : Thrackle G) (h : H ≤ G) :
    Thrackle H := by
  intro a b c d hab hbc hcd
  obtain ⟨h₁,h₂⟩ := ht hab hbc hcd
  exact ⟨fun e => h₁ ⟨h e.1,h e.2⟩, fun e => h₂ ⟨h e.1,h e.2⟩⟩

namespace Equilibrium

variable (h : Equilibrium z μ)

def positiveGraph (h : Equilibrium z μ) : SimpleGraph (Fin n) where
  Adj i j := 0 < μ i j
  symm := ⟨fun i j hij => by rw [h.symm]; exact hij⟩
  loopless := ⟨fun i => by rw [h.support i i (by simp)]; exact lt_irrefl _⟩

@[simp] theorem positiveGraph_adj {a b : Fin n} :
    h.positiveGraph.Adj a b ↔ 0 < μ a b := Iff.rfl

theorem positiveGraph_le : h.positiveGraph ≤ diameterGraph z := by
  intro i j e
  by_contra hn
  exact (positiveGraph_adj h |>.mp e).ne' (h.support _ _ hn)

theorem positiveGraph_zero (i j : Fin n) (hij : ¬ h.positiveGraph.Adj i j) :
    μ i j = 0 := le_antisymm (le_of_not_gt hij) (h.nonneg _ _)

theorem positive_order [NeZero n] (hf : Feasible z) (hi : Function.Injective z)
    (ho : BoundaryOrder z) (hp : ∀ i, ∃ j, ‖z i - z j‖ = 2) (hn : 3 ≤ n) :
    ∃ m : ℕ, ∃ _ : NeZero m, 2 ≤ m ∧ m ≤ n ∧ Nonempty (ContactOrder h.positiveGraph m) := by
  have ht := (diameterGraph_thrackle hf hi ho).mono h.positiveGraph_le
  have hd : ∀ i, ∃ j, h.positiveGraph.Adj i j := by
    intro i
    obtain ⟨j,hj⟩ := hp i
    exact h.positive_partner hf hi hj
  let m := (edgesUp h.positiveGraph).card
  have hm : 0 < m := by
    obtain ⟨j,e⟩ := hd 0
    have hj : 0 < j := lt_of_le_of_ne (Fin.zero_le _) e.ne
    exact Finset.card_pos.mpr ⟨(0,j),mem_edgesUp.mpr ⟨hj,e⟩⟩
  have hm' : NeZero m := ⟨hm.ne'⟩
  obtain ⟨o⟩ := ht.contactOrder (show (edgesUp h.positiveGraph).card = m from rfl) hd
  have hle := Fintype.card_le_of_injective o.siteStart o.start_mono.injective
  rw [Fintype.card_fin,Fintype.card_fin] at hle
  exact ⟨m,hm',by omega,ht.card_le,⟨o⟩⟩

end Equilibrium
end Erdos1045
