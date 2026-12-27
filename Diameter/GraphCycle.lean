module

public import Diameter.GraphRegular
import Diameter.BuildGroup0056

/-! # Odd cycle with pendant vertices -/

@[expose] public section

noncomputable section

namespace Erdos1045.Thrackle

open SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Multiplication by minus two turns the step of a regular star polygon
on an odd number of vertices into a single step. -/
def starPerm (k : ℕ) : Equiv.Perm (Fin (2*k+1)) :=
  Equiv.ofBijective (fun i => -(i+i)) (Finite.injective_iff_bijective.mp (by
    intro i j h
    have he : i+i = j+j := neg_injective h
    have hv := congrArg Fin.val he
    rw [Fin.val_add_eq_ite, Fin.val_add_eq_ite] at hv
    apply Fin.ext
    split_ifs at hv <;> omega))

theorem starPerm_step {k : ℕ} (hk : 1 ≤ k) (i j : Fin (2*k+1)) :
    (starPerm k j - starPerm k i).val = 1 ↔ (j-i).val = k := by
  let t : Fin (2*k+1) := ⟨k,by omega⟩
  have ht : t+t = -1 := by
    apply Fin.ext
    rw [Fin.coe_neg_one, Fin.val_add_eq_ite]
    have hv : t.val = k := rfl
    split <;> omega
  have hv : (starPerm k t).val = 1 := by
    change (-(t+t)).val = 1
    rw [ht,neg_neg,Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hd : starPerm k j - starPerm k i = starPerm k (j-i) := by
    change -(j+j) - -(i+i) = -((j-i)+(j-i))
    abel
  rw [hd]
  constructor
  · intro he
    exact congrArg Fin.val ((starPerm k).injective (Fin.ext (he.trans hv.symm)) : j-i = t)
  · intro he
    rw [show j-i = t from Fin.ext he]
    exact hv

theorem starPerm_adj {k : ℕ} (hk : 1 ≤ k) (i j : Fin (2*k+1)) :
    (cycleGraph (2*k+1)).Adj (starPerm k i) (starPerm k j) ↔
      (j-i).val = k ∨ (j-i).val = k + 1 := by
  rw [cycleGraph_adj', starPerm_step hk, starPerm_step hk]
  by_cases he : i = j
  · subst j
    simp
  have h := offset_rev he
  omega

/-- The core is an induced odd cycle and all other vertices are leaves,
each with a unique neighbor on this cycle. -/
theorem odd_cycle_leaves (ht : Thrackle G) (hfull : (edgesUp G).card = n) (hn : 0 < n) :
    ∃ l : ℕ, 3 ≤ l ∧ Odd l ∧ (core G).card = l ∧
      ∃ p : cycleGraph l ↪g G, Set.range p = ↑(core G) ∧
        ∀ x, x ∉ Set.range p → ∃ i, ∀ y, G.Adj x y ↔ y = p i := by
  obtain ⟨k,hk,hcard,c,hc,hshape,hleaf⟩ := ht.ordered_core hfull hn
  let f := starPerm k
  let p : cycleGraph (2*k+1) ↪g G := {
    toEmbedding := f.symm.toEmbedding.trans c.toEmbedding
    map_rel_iff' := by
      intro i j
      change G.Adj (c (f.symm i)) (c (f.symm j)) ↔ (cycleGraph _).Adj i j
      rw [hshape, ← starPerm_adj hk]
      change (cycleGraph _).Adj (f (f.symm i)) (f (f.symm j)) ↔ _
      rw [f.apply_symm_apply, f.apply_symm_apply] }
  have he (i) : p (f i) = c i := congrArg c (f.symm_apply_apply i)
  have hr : Set.range p = Set.range c := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨f.symm i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨f i,he i⟩
  refine ⟨2*k+1,by omega,⟨k,rfl⟩,hcard,p,hr.trans hc,?_⟩
  intro x hx
  rw [hr] at hx
  obtain ⟨i,hi⟩ := hleaf x hx
  exact ⟨f i,by rw [he]; exact hi⟩

theorem connected_of_full (ht : Thrackle G) (hfull : (edgesUp G).card = n) (hn : 0 < n) :
    G.Connected := by
  obtain ⟨l,hl,_,_,p,_,hleaf⟩ := ht.odd_cycle_leaves hfull hn
  let i : Fin l := ⟨0,by omega⟩
  have hr (j : Fin l) : G.Reachable (p i) (p j) :=
    (cycleGraph_preconnected i j).map p.toHom
  refine (connected_iff_exists_forall_reachable G).mpr ⟨p i,fun x => ?_⟩
  by_cases hx : x ∈ Set.range p
  · obtain ⟨j,rfl⟩ := hx
    exact hr j
  obtain ⟨j,hj⟩ := hleaf x hx
  exact (hr j).trans ((hj _).mpr rfl).symm.reachable

theorem exists_odd_cycle (ht : Thrackle G) (hfull : (edgesUp G).card = n) (hn : 0 < n) :
    ∃ v : Fin n, ∃ p : G.Walk v v, p.IsCycle ∧ Odd p.length ∧ p.length = (core G).card := by
  obtain ⟨l,hl,ho,hc,p,_,_⟩ := ht.odd_cycle_leaves hfull hn
  obtain ⟨v,q,hq,hql⟩ := (cycleGraph_isContained_iff hl).mp p.isContained
  exact ⟨v,q,hq,hql.symm ▸ ho,hql.trans hc.symm⟩

end Erdos1045.Thrackle
