module

public import Diameter.GraphCut

/-! # Classification of two-regular thrackles -/

@[expose] public section

namespace Erdos1045.Thrackle

open Finset

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Counting across a shortest chord forces the two possible offsets. -/
theorem regular_shape [NeZero n] (ht : Thrackle G)
    (hreg : ∀ i, (partners G univ i).card = 2) :
    ∃ k : ℕ, 1 ≤ k ∧ n = 2*k+1 ∧
      ∀ i j, G.Adj i j ↔ (j-i).val = k ∨ (j-i).val = k+1 := by
  classical
  let P (t : ℕ) := ∃ a b, G.Adj a b ∧ (b-a).val = t
  have hP : ∃ t, P t := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (partners G univ 0).card by rw [hreg]; omega)
    exact ⟨_,0,j,(mem_partners.mp hj).2,rfl⟩
  obtain ⟨a,b,e,he⟩ := Nat.find_spec hP
  have hmin : ∀ i j, G.Adj i j → (b-a).val ≤ (j-i).val :=
    fun i j f => he ▸ Nat.find_min' hP ⟨i,j,f,rfl⟩
  have hsize := ht.regular_min hreg e hmin
  have hshape : ∀ {i j}, G.Adj i j → (j-i).val = (b-a).val ∨ (j-i).val = (b-a).val + 1 := by
    intro i j f
    have h₁ := hmin _ _ f
    have h₂ := hmin _ _ f.symm
    have h₃ := offset_rev f.ne
    omega
  refine ⟨(b-a).val,offset_pos e.ne,hsize,fun i j => ⟨hshape,?_⟩⟩
  intro hj
  have hinj : Function.Injective (fun x : Fin n => (x-i).val) := by
    intro x y h
    have h' : x-i = y-i := Fin.ext h
    simpa using congrArg (· + i) h'
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp
    (show 1 < (partners G univ i).card by rw [hreg]; omega)
  have ex := (mem_partners.mp hx).2
  have ey := (mem_partners.mp hy).2
  have h₁ := hshape ex
  have h₂ := hshape ey
  have h₃ : (x-i).val ≠ (y-i).val := hinj.ne hxy
  have h : (j-i).val = (x-i).val ∨ (j-i).val = (y-i).val := by omega
  rcases h with h | h
  · exact (hinj h).symm ▸ ex
  · exact (hinj h).symm ▸ ey

theorem comap_order {l : ℕ} (ht : Thrackle G) (c : Fin l ↪o Fin n) :
    Thrackle (G.comap c) :=
  fun _ _ _ _ u v w => ht (c.strictMono u) (c.strictMono v) (c.strictMono w)

theorem core_nonempty (ht : Thrackle G) (hfull : (edgesUp G).card = n) (hn : 0 < n) :
    (core G).Nonempty := by
  let i : Fin n := ⟨0,hn⟩
  by_cases h : i ∈ core G
  · exact ⟨i,h⟩
  obtain ⟨j,hj,_⟩ := ht.leaf hfull h
  exact ⟨j,hj⟩

theorem core_regular (ht : Thrackle G) (hfull : (edgesUp G).card = n)
    {l : ℕ} (h : (core G).card = l) (i : Fin l) :
    (partners (G.comap ((core G).orderEmbOfFin h)) univ i).card = 2 := by
  let c := (core G).orderEmbOfFin h
  rw [← ht.core_degree hfull ((core G).orderEmbOfFin_mem h i)]
  refine card_bij (fun j _ => c j) ?_ ?_ ?_
  · intro j hj
    exact mem_partners.mpr ⟨(core G).orderEmbOfFin_mem h j,(mem_partners.mp hj).2⟩
  · exact fun _ _ _ _ he => c.injective he
  · intro x hx
    obtain ⟨hx',ex⟩ := mem_partners.mp hx
    have hmem : x ∈ Set.range c := by
      rw [show Set.range c = ↑(core G) from (core G).range_orderEmbOfFin h]
      exact hx'
    obtain ⟨j,rfl⟩ := hmem
    exact ⟨j,mem_partners.mpr ⟨mem_univ _,ex⟩,rfl⟩

/-- In boundary order, the nonleaves form the star polygon on an odd
number of vertices. Every other vertex has exactly one neighbor there. -/
theorem ordered_core (ht : Thrackle G) (hfull : (edgesUp G).card = n) (hn : 0 < n) :
    ∃ k : ℕ, 1 ≤ k ∧ (core G).card = 2*k+1 ∧
      ∃ c : Fin (2*k+1) ↪o Fin n, Set.range c = ↑(core G) ∧
        (∀ i j, G.Adj (c i) (c j) ↔ (j-i).val = k ∨ (j-i).val = k+1) ∧
        ∀ x, x ∉ Set.range c → ∃ i, ∀ y, G.Adj x y ↔ y = c i := by
  have hp := card_pos.mpr (ht.core_nonempty hfull hn)
  have hz : NeZero (core G).card := ⟨hp.ne'⟩
  obtain ⟨k,hk,hsize,_⟩ := (ht.comap_order ((core G).orderEmbOfFin rfl)).regular_shape
    (ht.core_regular hfull rfl)
  let c := (core G).orderEmbOfFin hsize
  have hc : Set.range c = ↑(core G) := (core G).range_orderEmbOfFin hsize
  refine ⟨k,hk,hsize,c,hc,?_,?_⟩
  · obtain ⟨l,_,hl,h⟩ := (ht.comap_order c).regular_shape (ht.core_regular hfull hsize)
    have he : l = k := by omega
    subst l
    exact h
  · intro x hx
    rw [hc] at hx
    obtain ⟨y,hy,h⟩ := ht.leaf hfull hx
    have hy' : y ∈ Set.range c := by rw [hc]; exact hy
    obtain ⟨i,rfl⟩ := hy'
    exact ⟨i,h⟩

end Erdos1045.Thrackle
