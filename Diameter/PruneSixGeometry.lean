module

public import Diameter.PruneSixDistance
public import Diameter.WordOrder
public import Diameter.SmallSixEquality

/-!
# Canonical six-site classification

Rotating an ordered optimizer by one after locating the even hub puts its
triangle at the three odd positions of the canonical word. Its labeled
distance matrix then determines the normalized configuration.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Small.SixEquality

open Word
open scoped ComplexConjugate

/-- The triangle occupies the odd positions in boundary order. -/
def label : Equiv.Perm (Fin 6) where
  toFun := ![1,3,5,4,0,2]
  invFun := ![4,0,5,1,3,2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def ordered : Sites := six ∘ label.symm

def model : Sites := Word.normalize ordered

def Linked (z : Sites) : Prop :=
  contact z 1 3 ∧ contact z 1 5 ∧ contact z 3 5 ∧
  contact z 1 4 ∧ contact z 3 0 ∧ contact z 5 2

theorem linked_of_contacts {z : Sites} (hc : Contacts (canonical 3) z) : Linked z := by
  refine ⟨(hc 1 3).mpr ?_, (hc 1 5).mpr ?_, (hc 3 5).mpr ?_,
    (hc 1 4).mpr ?_, (hc 3 0).mpr ?_, (hc 5 2).mpr ?_⟩ <;> unfold Adj <;> decide

theorem geometry {z : Sites} (hz : Optimal z) (hl : Linked z) :
    SameDistances z ordered := by
  obtain ⟨h13,h15,h35,h14,h30,h52⟩ := hl
  have hd := distances (hz.comp_perm label)
    ((d_one_iff _ _).mpr h13) ((d_one_iff _ _).mpr h15) ((d_one_iff _ _).mpr h35)
    ((d_one_iff _ _).mpr h14) ((d_one_iff _ _).mpr h30) ((d_one_iff _ _).mpr h52)
  intro i j
  simpa only [ordered, Function.comp_apply, Equiv.apply_symm_apply] using
    hd (label.symm i) (label.symm j)

private def edges : Fin 6 → Fin 6 → Bool :=
  ![![false,true,true,true,false,false], ![true,false,true,false,true,false],
    ![true,true,false,false,false,true], ![true,false,false,false,false,false],
    ![false,true,false,false,false,false], ![false,false,true,false,false,false]]

private theorem table_one (i j : Fin 6) : sixTable i j = 1 ↔ edges i j = true := by
  have ht : t ≠ 1 := by linarith [t_lt_half]
  have hu : 2*t ≠ 1 := by linarith [t_lt_half]
  fin_cases i <;> fin_cases j <;> norm_num [sixTable,edges,ht,hu]

theorem ordered_contacts : Contacts (canonical 3) ordered := by
  have hb : ∀ i j : Fin 6, edges (label.symm i) (label.symm j) = true ↔
      Adj (canonical 3) i j := by
    unfold Adj
    decide
  intro i j
  rw [← d_one_iff]
  simp only [ordered, Function.comp_apply, six_dist, table_one, hb]

private theorem direct {x y : Sites} (hx : Optimal x) (ho : BoundaryOrder x)
    (hy : 0 < orient (y 1) (y 3) (y 5)) (hd : SameDistances x y) :
    ∃ a u : ℂ, ‖u‖ = 1 ∧ ∀ i, y i = a + u * x i := by
  obtain ⟨a,u,hu,he|he⟩ := hd.motion (hx.injective.ne (show (1 : Fin 6) ≠ 0 by decide))
  · exact ⟨a,u,hu,he⟩
  · have hp := ho (by decide : (1 : Fin 6) < 3) (by decide : (3 : Fin 6) < 5)
    have h₀ := orient_direct hu 0 (conj (x 1)) (conj (x 3)) (conj (x 5))
    rw [orient_conj] at h₀
    have h : orient (y 1) (y 3) (y 5) = orient (x 1) (x 5) (x 3) := by
      simpa only [he,orient,add_sub_add_left_eq_sub,sub_zero] using h₀
    rw [h, orient_swap] at hy
    exact (hp.not_ge (neg_pos.mp hy).le).elim

private theorem ordered_positive : 0 < orient (ordered 1) (ordered 3) (ordered 5) := by
  change 0 < orient (six 0) (six 1) (six 2)
  norm_num [six, orient, planeDet]

private theorem unique {x : Sites} (hx : Optimal x)
    (hr : Realization (canonical 3) x) : x = model := by
  have hd := geometry hx (linked_of_contacts hr.contacts)
  obtain ⟨_,_,hv,hf⟩ := direct hx hr.order ordered_positive hd
  have ho : BoundaryOrder ordered := order_direct hr.order hv hf
  obtain ⟨hg,hb,hd'⟩ := normalize_ccw (m := 3) (by decide) ho
  obtain ⟨a,u,hu,he⟩ := direct hx hr.order
    (hb (by decide : (1 : Fin 6) < 3) (by decide : (3 : Fin 6) < 5)) (hd.trans hd')
  unfold model
  apply hr.gauge.eq_of_spins hg (u := u) (v := 1) (c := -a) hu norm_one
  intro i
  rw [he i]
  ring

theorem reduce (z : Sites) (hz : Optimal z) :
    ∃ (e : Equiv.Perm (Fin 6)) (y : Sites),
      Optimal y ∧ Realization (canonical 3) y ∧ SameDistances (z ∘ e) y := by
  obtain ⟨e,ho,hz'⟩ := hz.exists_boundaryOrder (by decide)
  obtain ⟨i,⟨h02,h03,h04⟩,h24,h14,h25⟩ := six_contacts hz' ho
  let y := turn (turn (z ∘ e) i) 1
  have hl : Linked y :=
    ⟨h24,contact_symm h02,contact_symm h04,h25,contact_symm h14,h03⟩
  have hy : Optimal y := turn_opt (turn_opt hz' i) 1
  have hb : BoundaryOrder y := turn_order (turn_order ho i) 1
  have hc := (geometry hy hl).symm.contacts ordered_contacts
  obtain ⟨hw,hr⟩ := realize_normalize (by decide) hy hb (anti_canonical 3) hc
  exact ⟨(Equiv.addLeft 1).trans ((Equiv.addLeft i).trans e), _, hw, hr,
    (normalize_ccw (m := 3) (by decide) hb).2.2⟩

theorem description : Word.Description (m := 3) model :=
  Word.description_of_unique (m := 3) (by decide) reduce (fun _ hx hr => unique hx hr)

theorem unique_description : ∃! z : Sites, Word.Description (m := 3) z :=
  ⟨model, description, fun _ hd => unique hd.optimal hd.realization⟩

end Erdos1045.Small.SixEquality

