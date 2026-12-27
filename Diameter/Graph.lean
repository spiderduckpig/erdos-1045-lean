module

public import Diameter.Defs
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Prod
import Diameter.BuildAfterOddSolution

/-!
# Diameter graphs in boundary order

In a thrackle the smaller and larger endpoints of the edges vary monotonically
together. The endpoint sum modulo the order gives a distinct label to each edge.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

variable {n : ℕ} {z : Fin n → ℂ} {G : SimpleGraph (Fin n)}

/-- The simple graph of contacts at distance two. -/
def diameterGraph (z : Fin n → ℂ) : SimpleGraph (Fin n) where
  Adj i j := ‖z i - z j‖ = 2
  symm := ⟨fun i j h => (norm_sub_rev (z j) (z i)).trans h⟩
  loopless := ⟨fun i => by simp⟩

@[simp] theorem diameterGraph_adj {i j : Fin n} :
    (diameterGraph z).Adj i j ↔ ‖z i - z j‖ = 2 := Iff.rfl

/-- One increasing representative per edge. -/
def edgesUp (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

@[simp] theorem mem_edgesUp {p : Fin n × Fin n} :
    p ∈ edgesUp G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by
  classical
  simp [edgesUp]

abbrev diameterEdges (z : Fin n → ℂ) := edgesUp (diameterGraph z)

theorem diameterGraph_connected (hn : 0 < n)
    (hcut : ∀ s : Set (Fin n), s.Nonempty → sᶜ.Nonempty →
      ∃ i ∈ s, ∃ j ∉ s, ‖z i - z j‖ = 2) : (diameterGraph z).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun a b => ?_, ⟨⟨0, hn⟩⟩⟩
  by_contra h
  let s := {i | (diameterGraph z).Reachable a i}
  obtain ⟨i, hi, j, hj, e⟩ := hcut s ⟨a, SimpleGraph.Reachable.rfl⟩ ⟨b, h⟩
  exact hj (SimpleGraph.Reachable.trans hi ((diameterGraph_adj.mpr e).reachable))

/-- Any two disjoint chords alternate in the circular order of the vertices. -/
def Thrackle (G : SimpleGraph (Fin n)) : Prop :=
  ∀ ⦃a b c d : Fin n⦄, a < b → b < c → c < d →
    ¬ (G.Adj a b ∧ G.Adj c d) ∧ ¬ (G.Adj a d ∧ G.Adj b c)

namespace Thrackle

theorem interleave (ht : Thrackle G) {a b c d : Fin n}
    (hab : a < b) (hcd : c < d) (e : G.Adj a b) (f : G.Adj c d) :
    (a ≤ c ∧ c ≤ b ∧ b ≤ d) ∨ (c ≤ a ∧ a ≤ d ∧ d ≤ b) := by
  rcases lt_trichotomy a c with h | h | h
  · have h₁ : c ≤ b := le_of_not_gt fun hbc => (ht hab hbc hcd).1 ⟨e, f⟩
    have h₂ : b ≤ d := le_of_not_gt fun hdb => (ht h hcd hdb).2 ⟨e, f⟩
    exact Or.inl ⟨h.le, h₁, h₂⟩
  · subst c
    rcases le_total b d with hbd | hdb
    · exact Or.inl ⟨le_rfl, hab.le, hbd⟩
    · exact Or.inr ⟨le_rfl, hcd.le, hdb⟩
  · have h₁ : a ≤ d := le_of_not_gt fun hda => (ht hcd hda hab).1 ⟨f, e⟩
    have h₂ : d ≤ b := le_of_not_gt fun hbd => (ht h hab hbd).2 ⟨f, e⟩
    exact Or.inr ⟨h.le, h₁, h₂⟩

theorem sum_injOn (ht : Thrackle G) :
    Set.InjOn (fun p : Fin n × Fin n => p.1 + p.2) (edgesUp G : Set (Fin n × Fin n)) := by
  rintro ⟨a, b⟩ he ⟨c, d⟩ hf h
  obtain ⟨hab, e⟩ := mem_edgesUp.mp he
  obtain ⟨hcd, f⟩ := mem_edgesUp.mp hf
  have horder := ht.interleave hab hcd e f
  change a + b = c + d at h
  have hv := congrArg Fin.val h
  rw [Fin.val_add_eq_ite, Fin.val_add_eq_ite] at hv
  change (a ≤ c ∧ c ≤ b ∧ b ≤ d) ∨ (c ≤ a ∧ a ≤ d ∧ d ≤ b) at horder
  have : a.val = c.val ∧ b.val = d.val := by
    split_ifs at hv <;> omega
  exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)

theorem card_le (ht : Thrackle G) : (edgesUp G).card ≤ n := by
  rw [← Finset.card_image_of_injOn ht.sum_injOn]
  simpa using Finset.card_le_univ ((edgesUp G).image fun p => p.1 + p.2)

/-- In the equality case each residue of the endpoint sum occurs. -/
theorem exists_sum (ht : Thrackle G) (hfull : (edgesUp G).card = n) (r : Fin n) :
    ∃ a b, a < b ∧ G.Adj a b ∧ a + b = r := by
  have h : ((edgesUp G).image fun p => p.1 + p.2) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn ht.sum_injOn, hfull, Finset.card_univ, Fintype.card_fin]
  have hr' : r ∈ (edgesUp G).image (fun p => p.1 + p.2) := by rw [h]; exact Finset.mem_univ _
  obtain ⟨p, hp, hr⟩ := Finset.mem_image.mp hr'
  exact ⟨p.1, p.2, (mem_edgesUp.mp hp).1, (mem_edgesUp.mp hp).2, hr⟩

end Thrackle

end Erdos1045
