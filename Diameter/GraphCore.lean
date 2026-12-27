module

public import Diameter.GraphTree
public import Diameter.GraphWalk
public import Mathlib.Data.Finset.Sort

/-!
# The core of a full thrackle

A neighbor that has another partner must be the first or last neighbor in
circular order. To exploit equality in the edge bound, assign each incidence
to the opposite endpoint if its vertex has degree at least two, and to its
own endpoint otherwise. Every vertex receives at most two incidences.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Thrackle

open Finset
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}

/-- Neighbors of a vertex lying in a given set. -/
def partners (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (a : Fin n) : Finset (Fin n) :=
  s.filter (G.Adj a)

@[simp] theorem mem_partners {s : Finset (Fin n)} :
    b ∈ partners G s a ↔ b ∈ s ∧ G.Adj a b := by simp [partners]

/-- The vertices of degree at least two. -/
def core (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.filter fun a => 1 < (partners G univ a).card

theorem mem_core : a ∈ core G ↔ 1 < (partners G univ a).card := by simp [core]

theorem other_partner (hb : b ∈ core G) (a : Fin n) : ∃ y, G.Adj b y ∧ a ≠ y := by
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp (mem_core.mp hb)
  by_cases h : a = u
  · exact ⟨v,(mem_partners.mp hv).2,h.symm ▸ hne⟩
  · exact ⟨u,(mem_partners.mp hu).2,h⟩

theorem partners_subset (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (a : Fin n) :
    partners G s a ⊆ partners G univ a :=
  fun _ h => mem_partners.mpr ⟨mem_univ _,(mem_partners.mp h).2⟩

theorem same_side [NeZero n] (ht : Thrackle G) {x y : Fin n}
    (e : G.Adj a b) (f : G.Adj a x) (g : G.Adj b y) (hxb : x ≠ b) (hay : a ≠ y) :
    (x-a).val < (b-a).val ↔ (y-a).val < (b-a).val := by
  by_cases hxy : x = y
  · rw [hxy]
  have hc := ht.cross f g e.ne hay hxb hxy
  omega

theorem core_neighbors_le_two (ht : Thrackle G) (a : Fin n) :
    (partners G (core G) a).card ≤ 2 := by
  have := a.neZero
  by_cases hp : (partners G univ a).Nonempty
  · obtain ⟨q,hq,hm⟩ := exists_min_image (partners G univ a) (fun x => (x-a).val) hp
    obtain ⟨r,hr,hM⟩ := exists_max_image (partners G univ a) (fun x => (x-a).val) hp
    suffices partners G (core G) a ⊆ {q,r} from (card_le_card this).trans card_le_two
    intro b hb
    have hbu := partners_subset G (core G) a hb
    obtain ⟨hb',e⟩ := mem_partners.mp hb
    obtain ⟨y,g,hay⟩ := other_partner hb' a
    have hinj : Function.Injective (fun x : Fin n => (x-a).val) := by
      intro x y he
      have h : x-a = y-a := Fin.ext he
      simpa using congrArg (· + a) h
    rw [mem_insert,mem_singleton]
    by_cases hq' : q = b
    · exact Or.inl hq'.symm
    by_cases hr' : r = b
    · exact Or.inr hr'.symm
    have h₁ := ht.same_side e (mem_partners.mp hq).2 g hq' hay
    have h₂ := ht.same_side e (mem_partners.mp hr).2 g hr' hay
    have h₃ := lt_of_le_of_ne (hm b hbu) (hinj.ne hq')
    exact ((h₂.mpr (h₁.mp h₃)).not_ge (hM b hbu)).elim
  · exact (card_le_card (partners_subset G (core G) a)).trans
      (by rw [not_nonempty_iff_eq_empty.mp hp,card_empty]; omega)

theorem sum_partners_swap (G : SimpleGraph (Fin n)) (s t : Finset (Fin n)) :
    ∑ a ∈ s, (partners G t a).card = ∑ b ∈ t, (partners G s b).card := by
  simp only [partners,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [SimpleGraph.adj_comm]

theorem sum_partners (G : SimpleGraph (Fin n)) :
    ∑ a, (partners G univ a).card = 2 * (edgesUp G).card := by
  have h (a : Fin n) : partners G univ a = G.neighborFinset a := by ext; simp
  simp_rw [h, SimpleGraph.card_neighborFinset_eq_degree]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, edgesUp_card_edgeFinset]

def charge (G : SimpleGraph (Fin n)) (a : Fin n) : ℕ :=
  (partners G (core G) a).card + if a ∈ core G then 0 else (partners G univ a).card

theorem sum_charge (G : SimpleGraph (Fin n)) : ∑ a, charge G a = 2 * (edgesUp G).card := by
  unfold charge
  rw [sum_add_distrib, sum_partners_swap, ← sum_partners]
  have h : (univ.filter (fun a => a ∈ core G)) = core G := by ext; simp
  conv_lhs => lhs; rw [← h, sum_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  split <;> simp_all

theorem charge_le (ht : Thrackle G) (a : Fin n) : charge G a ≤ 2 := by
  unfold charge
  by_cases ha : a ∈ core G
  · simpa [ha] using ht.core_neighbors_le_two a
  · rw [ite_eq_right ha]
    have h := mt mem_core.mpr ha
    have h' := card_le_card (partners_subset G (core G) a)
    omega

theorem charge_eq (ht : Thrackle G) (hfull : (edgesUp G).card = n) (a : Fin n) :
    charge G a = 2 := by
  have he : ∑ b, charge G b = ∑ _b : Fin n, (2 : ℕ) := by
    rw [sum_charge,hfull]
    simp [mul_comm]
  exact (sum_eq_sum_iff_of_le (fun b _ => ht.charge_le b)).mp he a (mem_univ _)

theorem core_degree (ht : Thrackle G) (hfull : (edgesUp G).card = n) (ha : a ∈ core G) :
    (partners G (core G) a).card = 2 := by
  simpa [charge,ha] using ht.charge_eq hfull a

theorem leaf (ht : Thrackle G) (hfull : (edgesUp G).card = n) (ha : a ∉ core G) :
    ∃ b ∈ core G, ∀ x, G.Adj a x ↔ x = b := by
  have h := ht.charge_eq hfull a
  rw [charge,ite_eq_right ha] at h
  have h₁ := card_le_card (partners_subset G (core G) a)
  have h₂ := mt mem_core.mpr ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (partners G (core G) a).card by omega)
  obtain ⟨hb',e⟩ := mem_partners.mp hb
  refine ⟨b,hb',fun x => ⟨fun f => ?_, fun he => he.symm ▸ e⟩⟩
  exact card_le_one.mp (le_of_not_gt h₂) x (mem_partners.mpr ⟨mem_univ _,f⟩)
    b (mem_partners.mpr ⟨mem_univ _,e⟩)

end Erdos1045.Thrackle
