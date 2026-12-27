module

public import Diameter.GraphMatching
public import Diameter.GraphCore

/-! # Incidences across a cut with one exceptional contact -/

@[expose] public section

namespace Erdos1045.Thrackle

open Finset

variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}

/-- Both endpoints belong to the forward arc. -/
def arc (a b : Fin n) : Finset (Fin n) :=
  univ.filter fun i => (i-a).val ≤ (b-a).val

@[simp] theorem mem_arc {i : Fin n} : i ∈ arc a b ↔ (i-a).val ≤ (b-a).val := by
  simp [arc]

theorem arc_card [NeZero n] (a b : Fin n) : (arc a b).card = (b-a).val + 1 := by
  rw [← card_range ((b-a).val+1)]
  refine card_bij (fun i _ => (i-a).val) ?_ ?_ ?_
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_arc.mp hi))
  · intro i _ j _ he
    have h : i-a = j-a := Fin.ext he
    simpa using congrArg (· + a) h
  · intro k hk
    have h := mem_range.mp hk
    let t : Fin n := ⟨k,by omega⟩
    have ht : (t+a-a).val = k := by rw [add_sub_cancel_right]
    exact ⟨t+a,mem_arc.mpr (by omega),ht⟩

theorem weighted_cut {A : Type*} [AddCommMonoid A] {S : Finset (Fin n)}
    (e : G.Adj a b) (ha : a ∈ S) (hb : b ∈ S)
    (hcut : ∀ i j, G.Adj i j → (i,j) ≠ (a,b) → (i,j) ≠ (b,a) → (i ∈ S ↔ j ∉ S))
    {μ : Fin n → Fin n → A} (hs : ∀ i j, μ i j = μ j i)
    (hsupp : ∀ i j, ¬ G.Adj i j → μ i j = 0) :
    (∑ i ∈ S, ∑ j, μ i j) = (∑ i ∈ Sᶜ, ∑ j, μ i j) + (μ a b + μ a b) := by
  have hnear : ∀ i ∈ S, ∀ j ∈ S, (i,j) ≠ (a,b) → (i,j) ≠ (b,a) → μ i j = 0 := by
    intro i hi j hj h₁ h₂
    exact hsupp i j fun f => ((hcut i j f h₁ h₂).mp hi) hj
  have hfar : ∀ i ∈ Sᶜ, ∀ j ∈ Sᶜ, μ i j = 0 := by
    intro i hi j hj
    have hi' := mem_compl.mp hi
    have h₁ : (i,j) ≠ (a,b) := fun h => hi' ((Prod.mk.inj h).1.symm ▸ ha)
    have h₂ : (i,j) ≠ (b,a) := fun h => hi' ((Prod.mk.inj h).1.symm ▸ hb)
    exact hsupp i j fun f => hi' ((hcut i j f h₁ h₂).mpr (mem_compl.mp hj))
  have hrow : ∀ i ∈ S, ∑ j ∈ S, μ i j =
      (if i = a then μ a b else 0) + (if i = b then μ a b else 0) := by
    intro i hi
    by_cases hia : i = a
    · subst i
      rw [ite_eq_left rfl, ite_eq_right e.ne, add_zero, sum_eq_single_of_mem b hb]
      intro j hj hjb
      exact hnear a ha j hj (fun h => hjb (Prod.mk.inj h).2) (fun h => e.ne (Prod.mk.inj h).1)
    by_cases hib : i = b
    · subst i
      rw [ite_eq_right hia, ite_eq_left rfl, zero_add, sum_eq_single_of_mem a ha, hs b a]
      intro j hj hja
      exact hnear b hb j hj (fun h => hia (Prod.mk.inj h).1) (fun h => hja (Prod.mk.inj h).2)
    rw [ite_eq_right hia, ite_eq_right hib, add_zero]
    exact sum_eq_zero fun j hj => hnear i hi j hj
      (fun h => hia (Prod.mk.inj h).1) (fun h => hib (Prod.mk.inj h).1)
  have hAA : (∑ i ∈ S, ∑ j ∈ S, μ i j) = μ a b + μ a b := by
    rw [sum_congr rfl hrow, sum_add_distrib]
    simp [ha,hb]
  have hBB : (∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, μ i j) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero (hfar i hi)
  have hAB : (∑ i ∈ S, ∑ j ∈ Sᶜ, μ i j) = (∑ i ∈ Sᶜ, ∑ j ∈ S, μ i j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hs j i
  have hsplit (i : Fin n) : ∑ j, μ i j = (∑ j ∈ S, μ i j) + ∑ j ∈ Sᶜ, μ i j :=
    (sum_add_sum_compl S (μ i)).symm
  simp_rw [hsplit, sum_add_distrib]
  rw [hAA,hBB,hAB,add_zero,add_comm]

theorem min_weighted_cut [NeZero n] (ht : Thrackle G) (e : G.Adj a b)
    (hmin : ∀ i j, G.Adj i j → (b-a).val ≤ (j-i).val)
    {A : Type*} [AddCommMonoid A] {μ : Fin n → Fin n → A}
    (hs : ∀ i j, μ i j = μ j i) (hsupp : ∀ i j, ¬ G.Adj i j → μ i j = 0) :
    (∑ i ∈ arc a b, ∑ j, μ i j) =
      (∑ i ∈ (arc a b)ᶜ, ∑ j, μ i j) + (μ a b + μ a b) := by
  refine weighted_cut e (by simp) (by simp) ?_ hs hsupp
  intro i j f h₁ h₂
  simpa [not_le] using ht.cut_of_min e hmin i j f h₁ h₂

theorem regular_min [NeZero n] (ht : Thrackle G)
    (hreg : ∀ i, (partners G univ i).card = 2) (e : G.Adj a b)
    (hmin : ∀ i j, G.Adj i j → (b-a).val ≤ (j-i).val) :
    n = 2 * (b-a).val + 1 := by
  classical
  let μ : Fin n → Fin n → ℕ := fun i j => if G.Adj i j then 1 else 0
  have hs : ∀ i j, μ i j = μ j i := by intro i j; simp only [μ,SimpleGraph.adj_comm]
  have hsupp : ∀ i j, ¬ G.Adj i j → μ i j = 0 := fun i j h => by simp [μ,h]
  have hrow (i : Fin n) : ∑ j, μ i j = 2 := by
    simpa [μ,partners] using hreg i
  have h := ht.min_weighted_cut e hmin hs hsupp
  simp_rw [hrow, sum_const, smul_eq_mul, card_compl, Fintype.card_fin, arc_card] at h
  have he : μ a b = 1 := by simp [μ,e]
  omega

end Erdos1045.Thrackle
