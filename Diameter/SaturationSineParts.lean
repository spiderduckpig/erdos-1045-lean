module

public import Diameter.SaturationSineChords
import Diameter.BuildAfterRegularGridData

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset

/-- Split [a,b) at the cuts in A. A part contains its left endpoint
and excludes its right endpoint. -/
def parts (A : Finset ℕ) (a b : ℕ) : Finset (ℕ × ℕ) :=
  (Ico a b ×ˢ Ioc a b).filter fun r =>
    r.1 < r.2 ∧ (r.1 = a ∨ r.1 ∈ A) ∧ (r.2 = b ∨ r.2 ∈ A) ∧
    ∀ j ∈ A, ¬ (r.1 < j ∧ j < r.2)

variable {A : Finset ℕ} {a b i : ℕ} {r s : ℕ × ℕ}

theorem mem_parts :
    r ∈ parts A a b ↔ a ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ b ∧
      (r.1 = a ∨ r.1 ∈ A) ∧ (r.2 = b ∨ r.2 ∈ A) ∧
      ∀ j ∈ A, ¬ (r.1 < j ∧ j < r.2) := by
  simp only [parts,mem_filter,mem_product,mem_Ico,mem_Ioc]
  constructor
  · rintro ⟨⟨⟨ha,_⟩,⟨_,hb⟩⟩,hr,he⟩
    exact ⟨ha,hr,hb,he⟩
  · rintro ⟨ha,hr,hb,he⟩
    exact ⟨⟨⟨ha,hr.trans_le hb⟩,⟨ha.trans_lt hr,hb⟩⟩,hr,he⟩

theorem part_exists (A : Finset ℕ) (hi : i ∈ Ico a b) :
    ∃ r ∈ parts A a b, i ∈ Ico r.1 r.2 := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  let L := (insert a A).filter fun k => k ≤ i
  let R := (insert b A).filter fun k => i < k
  have hL : a ∈ L := mem_filter.mpr ⟨mem_insert_self _ _,ha⟩
  have hR : b ∈ R := mem_filter.mpr ⟨mem_insert_self _ _,hb⟩
  let x := L.max' ⟨a,hL⟩
  let y := R.min' ⟨b,hR⟩
  have ha' : a ≤ x := L.le_max' _ hL
  have hb' : y ≤ b := R.min'_le _ hR
  obtain ⟨hx,hxi⟩ := mem_filter.mp (show x ∈ L from L.max'_mem _)
  obtain ⟨hy,hiy⟩ := mem_filter.mp (show y ∈ R from R.min'_mem _)
  refine ⟨(x,y),mem_parts.mpr ⟨ha',hxi.trans_lt hiy,hb',mem_insert.mp hx,mem_insert.mp hy,?_⟩,
    mem_Ico.mpr ⟨hxi,hiy⟩⟩
  rintro j hj ⟨hxj,hjy⟩
  rcases le_or_gt j i with h|h
  · exact hxj.not_ge (L.le_max' j (mem_filter.mpr ⟨mem_insert_of_mem hj,h⟩))
  · exact hjy.not_ge (R.min'_le j (mem_filter.mpr ⟨mem_insert_of_mem hj,h⟩))

theorem parts_unique (hr : r ∈ parts A a b) (hs : s ∈ parts A a b)
    (hi : i ∈ Ico r.1 r.2) (hj : i ∈ Ico s.1 s.2) : r = s := by
  obtain ⟨ha,_,hb,hx,hy,hn⟩ := mem_parts.mp hr
  obtain ⟨ha',_,hb',hx',hy',hn'⟩ := mem_parts.mp hs
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
  obtain ⟨h₃,h₄⟩ := mem_Ico.mp hj
  apply Prod.ext
  · apply le_antisymm
    · by_contra! h
      exact hn' _ (hx.resolve_left (by omega)) ⟨h,h₁.trans_lt h₄⟩
    · by_contra! h
      exact hn _ (hx'.resolve_left (by omega)) ⟨h,h₃.trans_lt h₂⟩
  · apply le_antisymm
    · by_contra! h
      exact hn _ (hy'.resolve_left (by omega)) ⟨h₁.trans_lt h₄,h⟩
    · by_contra! h
      exact hn' _ (hy.resolve_left (by omega)) ⟨h₃.trans_lt h₂,h⟩

theorem sum_parts {α : Type*} [AddCommMonoid α] (f : ℕ → α) (A : Finset ℕ) (a b : ℕ) :
    (∑ i ∈ Ico a b, f i) = ∑ r ∈ parts A a b, ∑ i ∈ Ico r.1 r.2, f i := by
  have he : Ico a b = (parts A a b).biUnion (fun r => Ico r.1 r.2) := by
    ext i
    rw [mem_biUnion]
    refine ⟨part_exists A,?_⟩
    rintro ⟨r,hr,hi⟩
    obtain ⟨h₁,_,h₂,_⟩ := mem_parts.mp hr
    exact mem_Ico.mpr ⟨h₁.trans (mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans_le h₂⟩
  rw [he,sum_biUnion]
  intro r hr s hs hne
  exact disjoint_left.mpr fun _ hi hj => hne (parts_unique hr hs hi hj)

end Erdos1045.Sine
