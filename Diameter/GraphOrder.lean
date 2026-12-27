module

public import Diameter.GraphHalf
import Diameter.BuildGroup0030

/-! # An antipodal ordering of all directed contacts, with consecutive source runs -/

@[expose] public section

namespace Erdos1045

open Finset

/-- The source and target labels of consecutive sides. A site is the
source on the half-open cyclic interval between consecutive starts. -/
structure ContactOrder {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) (m : ℕ) [NeZero m] where
  source : Fin (2*m) → Fin n
  target : Fin (2*m) → Fin n
  siteStart : Fin n → Fin (2*m)
  source_half : ∀ r, source (r + Word.half m) = target r
  target_half : ∀ r, target (r + Word.half m) = source r
  source_mono : Monotone source
  start_mono : StrictMono siteStart
  start_zero : siteStart 0 = 0
  source_start : ∀ i, source (siteStart i) = i
  start_le : ∀ i r, siteStart i ≤ r ↔ i ≤ source r
  first : ∀ r, r.val < m → source r < target r
  adj : ∀ r, G.Adj (source r) (target r)
  complete : ∀ i j, G.Adj i j → ∃ r, source r = i ∧ target r = j
  inj : Function.Injective (fun r => (source r,target r))
  interval : ∀ i r, source r = i ↔
    (r - siteStart i).val < (siteStart (i+1) - siteStart i).val

variable {n m : ℕ} [NeZero n] [NeZero m] {G : SimpleGraph (Fin n)}

theorem exists_cyclic_starts (hn : 2 ≤ n) (f : Fin m → Fin n)
    (hf : Monotone f) (hs : Function.Surjective f) :
    ∃ g : Fin n → Fin m, StrictMono g ∧ g 0 = 0 ∧ (∀ i, f (g i) = i) ∧
      (∀ i r, g i ≤ r ↔ i ≤ f r) ∧
      ∀ i r, f r = i ↔ (r-g i).val < (g (i+1)-g i).val := by
  have hex (i : Fin n) : ∃ r, f r = i ∧ ∀ s, f s = i → r ≤ s := by
    let S := univ.filter fun r => f r = i
    obtain ⟨s,hs⟩ := hs i
    have hS : S.Nonempty := ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
    exact ⟨S.min' hS,(mem_filter.mp (S.min'_mem hS)).2,
      fun r h => min'_le S r (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  choose g hfg hmin using hex
  have hle (i r) : g i ≤ r ↔ i ≤ f r := by
    constructor
    · intro h
      exact (hfg i) ▸ hf h
    · intro h
      rcases h.eq_or_lt with he | he
      · exact hmin i r he.symm
      · by_contra hn
        exact he.not_ge ((hfg i) ▸ hf (le_of_not_ge hn))
  have hzero : g 0 = 0 := le_antisymm ((hle 0 0).mpr (Fin.zero_le _)) (Fin.zero_le _)
  have hmono : StrictMono g := by
    intro i j hij
    exact lt_of_not_ge (fun h => hij.not_ge (by simpa [hfg] using hf h))
  refine ⟨g,hmono,hzero,hfg,hle,?_⟩
  intro i r
  have hlow := hle i r
  have hzn : (0 : Fin n).val = 0 := rfl
  have hzm : (0 : Fin m).val = 0 := rfl
  have hone : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt hn)
  have hsub := Fin.coe_int_sub_eq_ite r (g i)
  have hdiff := Fin.coe_int_sub_eq_ite (g (i+1)) (g i)
  by_cases h : i.val+1 < n
  · have hi : (i+1).val = i.val+1 := Fin.val_add_one_of_lt' h
    have hlt := hmono (show i < i+1 by omega)
    have hhigh := hle (i+1) r
    split_ifs at hsub hdiff <;> omega
  · have hi : i+1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add_eq_ite, hone, Fin.val_zero]
      split <;> omega
    have hlt := hmono (show (0 : Fin n) < i by omega)
    rw [hzero] at hlt
    rw [hi,hzero] at hdiff
    rw [hi,hzero]
    split_ifs at hsub hdiff <;> omega

theorem Thrackle.contactOrder (ht : Thrackle G) (hm : (edgesUp G).card = m)
    (hp : ∀ i, ∃ j, G.Adj i j) : Nonempty (ContactOrder G m) := by
  obtain ⟨Q⟩ := ht.contactHalf hm
  have hn : 2 ≤ n := by
    obtain ⟨j,hj⟩ := hp 0
    have := hj.ne
    omega
  let f := fun r => (Q.directed r).1
  have hsurj : Function.Surjective f := by
    intro i
    obtain ⟨j,e⟩ := hp i
    obtain ⟨r,hr⟩ := Q.directed_onto e
    exact ⟨r,congrArg Prod.fst hr⟩
  obtain ⟨g,hmono,hzero,hfg,hle,hint⟩ :=
    exists_cyclic_starts hn f (Q.source_mono ht) hsurj
  refine ⟨{
    source := f
    target := fun r => (Q.directed r).2
    siteStart := g
    source_half := fun r => congrArg Prod.fst (Q.directed_half r)
    target_half := fun r => congrArg Prod.snd (Q.directed_half r)
    source_mono := Q.source_mono ht
    start_mono := hmono
    start_zero := hzero
    source_start := hfg
    start_le := hle
    first := Q.directed_first
    adj := Q.directed_adj
    complete := ?_
    inj := Q.directed_inj
    interval := hint }⟩
  intro i j e
  obtain ⟨r,hr⟩ := Q.directed_onto e
  exact ⟨r,congrArg Prod.fst hr,congrArg Prod.snd hr⟩

end Erdos1045
