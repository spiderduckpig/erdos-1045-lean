module

public import Diameter.SmallSixSide
public import Diameter.ConvexOptimal
public import Diameter.GraphConvex
public import Diameter.SaturationVariation

@[expose] public section

noncomputable section

namespace Erdos1045.Small

abbrev Sites := Fin 6 → ℂ

def contact (z : Sites) (i j : Fin 6) : Prop := ‖z i - z j‖ = 2

theorem contact_symm {z : Sites} {i j : Fin 6} (h : contact z i j) : contact z j i :=
  (norm_sub_rev _ _).trans h

def turn (z : Sites) (r : Fin 6) : Sites := z ∘ Equiv.addLeft r

theorem turn_opt {z : Sites} (hz : Optimal z) (r : Fin 6) : Optimal (turn z r) :=
  hz.comp_perm _

theorem turn_order {z : Sites} (ho : BoundaryOrder z) (r : Fin 6) : BoundaryOrder (turn z r) := by
  intro i j k hij hjk
  apply ho.of_cyclic
  change r+i < r+j ∧ r+j < r+k ∨ r+j < r+k ∧ r+k < r+i ∨ r+k < r+i ∧ r+i < r+j
  simp only [Fin.lt_def, Fin.val_add_eq_ite] at *
  split_ifs <;> omega

private theorem side_ne {z : Sites} (hz : Optimal z) (ho : BoundaryOrder z) (i : Fin 6) :
    ¬ contact z i (i+1) := (side_strict hz ho i).ne

private theorem adjacent_cut {z : Sites} (hz : Optimal z) (ho : BoundaryOrder z) :
    contact z 0 2 ∨ contact z 1 3 ∨ contact z 3 5 ∨ contact z 4 0 := by
  obtain ⟨i,hi,j,hj,he⟩ := hz.diameter_cut {0,3} ⟨0, by simp⟩ ⟨1, by simp⟩
  change contact z i j at he
  have hi' : i = 0 ∨ i = 3 := hi
  have hj' : j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 := by
    fin_cases j <;> simp_all [Set.mem_insert_iff]
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl
  · exact (side_ne hz ho 0 he).elim
  · exact .inl he
  · exact .inr (.inr (.inr (contact_symm he)))
  · exact (side_ne hz ho 5 (contact_symm he)).elim
  · exact .inr (.inl (contact_symm he))
  · exact (side_ne hz ho 2 (contact_symm he)).elim
  · exact (side_ne hz ho 3 he).elim
  · exact .inr (.inr (.inl he))

private theorem two_short_logic {a b c d e f : Prop}
    (h0 : a ∨ b ∨ d ∨ e) (h1 : b ∨ c ∨ e ∨ f) (h2 : c ∨ d ∨ f ∨ a) :
    (a ∧ (b ∨ e)) ∨ (b ∧ (c ∨ f)) ∨ (c ∧ (d ∨ a)) ∨
    (d ∧ (e ∨ b)) ∨ (e ∧ (f ∨ c)) ∨ (f ∧ (a ∨ d)) := by
  grind

theorem two_short {z : Sites} (hz : Optimal z) (ho : BoundaryOrder z) :
    ∃ w : Sites, Optimal w ∧ BoundaryOrder w ∧ contact w 0 2 ∧
      (contact w 1 3 ∨ contact w 4 0) := by
  have h0 := adjacent_cut hz ho
  have h1 : contact z 1 3 ∨ contact z 2 4 ∨ contact z 4 0 ∨ contact z 5 1 :=
    adjacent_cut (turn_opt hz 1) (turn_order ho 1)
  have h2 : contact z 2 4 ∨ contact z 3 5 ∨ contact z 5 1 ∨ contact z 0 2 :=
    adjacent_cut (turn_opt hz 2) (turn_order ho 2)
  rcases two_short_logic h0 h1 h2 with ⟨a,h⟩ | ⟨a,h⟩ | ⟨a,h⟩ | ⟨a,h⟩ | ⟨a,h⟩ | ⟨a,h⟩
  · exact ⟨z,hz,ho,a,h⟩
  · exact ⟨_,turn_opt hz 1,turn_order ho 1,a,h⟩
  · exact ⟨_,turn_opt hz 2,turn_order ho 2,a,h⟩
  · exact ⟨_,turn_opt hz 3,turn_order ho 3,a,h⟩
  · exact ⟨_,turn_opt hz 4,turn_order ho 4,a,h⟩
  · exact ⟨_,turn_opt hz 5,turn_order ho 5,a,h⟩

/-- A site with contacts at offsets two, three and four. -/
def Hub (z : Sites) : Prop := contact z 0 2 ∧ contact z 0 3 ∧ contact z 0 4

/-- A diameter path through all six sites, with the three opposite contacts. -/
def Chain (z : Sites) : Prop :=
  contact z 0 2 ∧ contact z 1 3 ∧ contact z 0 3 ∧ contact z 1 4 ∧ contact z 2 5

private theorem hub_of_short {z : Sites} (hz : Optimal z) (ho : BoundaryOrder z)
    (h02 : contact z 0 2) (h40 : contact z 4 0) : Hub z := by
  have ht := diameterGraph_thrackle hz.1 hz.injective ho
  refine ⟨h02,?_,contact_symm h40⟩
  obtain ⟨j,hj⟩ := hz.diameter_partner (by decide) 3
  change contact z 3 j at hj
  fin_cases j
  · exact contact_symm hj
  · have h := (ht (a := 0) (b := 1) (c := 3) (d := 4) (by decide) (by decide) (by decide)).2
    exact (h ⟨contact_symm h40, contact_symm hj⟩).elim
  · exact (side_ne hz ho 2 (contact_symm hj)).elim
  · simp [contact] at hj
  · exact (side_ne hz ho 3 hj).elim
  · have h := (ht (a := 0) (b := 2) (c := 3) (d := 5) (by decide) (by decide) (by decide)).1
    exact (h ⟨h02,hj⟩).elim

private theorem chain_of_short {z : Sites} (hz : Optimal z) (ho : BoundaryOrder z)
    (h02 : contact z 0 2) (h13 : contact z 1 3)
    (h24 : ¬ contact z 2 4) (h51 : ¬ contact z 5 1) : Chain z := by
  have ht := diameterGraph_thrackle hz.1 hz.injective ho
  have h04 : ¬ contact z 0 4 := fun h =>
    (ht (a := 0) (b := 1) (c := 3) (d := 4) (by decide) (by decide) (by decide)).2 ⟨h,h13⟩
  have h35 : ¬ contact z 3 5 := fun h =>
    (ht (a := 0) (b := 2) (c := 3) (d := 5) (by decide) (by decide) (by decide)).1 ⟨h02,h⟩
  refine ⟨h02,h13,?_,?_,?_⟩
  · obtain ⟨i,hi,j,hj,he⟩ := hz.diameter_cut {0,2,5} ⟨0, by simp⟩ ⟨1, by simp⟩
    change contact z i j at he
    have hi' : i = 0 ∨ i = 2 ∨ i = 5 := hi
    have hj' : j = 1 ∨ j = 3 ∨ j = 4 := by
      fin_cases j <;> simp at hj ⊢
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl
    · exact (side_ne hz ho 0 he).elim
    · exact he
    · exact (h04 he).elim
    · exact (side_ne hz ho 1 (contact_symm he)).elim
    · exact (side_ne hz ho 2 he).elim
    · exact (h24 he).elim
    · exact (h51 he).elim
    · exact (h35 (contact_symm he)).elim
    · exact (side_ne hz ho 4 (contact_symm he)).elim
  · obtain ⟨j,hj⟩ := hz.diameter_partner (by decide) 4
    change contact z 4 j at hj
    fin_cases j
    · exact (h04 (contact_symm hj)).elim
    · exact contact_symm hj
    · exact (h24 (contact_symm hj)).elim
    · exact (side_ne hz ho 3 (contact_symm hj)).elim
    · simp [contact] at hj
    · exact (side_ne hz ho 4 hj).elim
  · obtain ⟨j,hj⟩ := hz.diameter_partner (by decide) 5
    change contact z 5 j at hj
    fin_cases j
    · exact (side_ne hz ho 5 hj).elim
    · exact (h51 hj).elim
    · exact contact_symm hj
    · exact (h35 (contact_symm hj)).elim
    · exact (side_ne hz ho 4 (contact_symm hj)).elim
    · simp [contact] at hj

/-- Two cases suffice for six points, independently of saturation. -/
theorem six_cases : ∃ z : Sites, Optimal z ∧ BoundaryOrder z ∧ (Hub z ∨ Chain z) := by
  obtain ⟨w,hw,hwo⟩ := exists_optimal_boundaryOrder 6 (by decide)
  obtain ⟨z,hz,ho,h02,h13 | h40⟩ := two_short hw hwo
  · by_cases h24 : contact z 2 4
    · exact ⟨_,turn_opt hz 2,turn_order ho 2,
        .inl (hub_of_short (turn_opt hz 2) (turn_order ho 2) h24 h02)⟩
    by_cases h51 : contact z 5 1
    · exact ⟨_,turn_opt hz 1,turn_order ho 1,
        .inl (hub_of_short (turn_opt hz 1) (turn_order ho 1) h13 h51)⟩
    exact ⟨_,hz,ho,.inr (chain_of_short hz ho h02 h13 h24 h51)⟩
  · exact ⟨_,hz,ho,.inl (hub_of_short hz ho h02 h40)⟩

theorem six_of_bounds
    (hub : ∀ z : Sites, Optimal z → BoundaryOrder z → Hub z → ¬ contact z 2 4 →
      Δ z ≤ 2^33 * t^9)
    (chain : ∀ z : Sites, Optimal z → BoundaryOrder z → Chain z → Δ z ≤ 2^33 * t^9) :
    M 6 = 2^33 * (2 - Real.sqrt 3)^9 := by
  obtain ⟨z,hz,ho,h⟩ := six_cases
  refine le_antisymm ?_ six_lower
  rw [← hz.2]
  rcases h with h | h
  · by_cases h24 : contact z 2 4
    · let σ := Equiv.swap (1:Fin 6) 4
      let τ := Equiv.swap (1:Fin 6) 2
      exact delta_six_triangle_perm hz.1 (τ.trans σ) h.1 h.2.2 h24
    exact hub z hz ho h h24
  · exact chain z hz ho h

end Erdos1045.Small
