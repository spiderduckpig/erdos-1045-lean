module

public import Diameter.GraphAcross
public import Diameter.GraphCore
import Diameter.BuildAfterGraphSums

/-! # The endpoint walk of a full set of contacts -/

@[expose] public section

namespace Erdos1045.ContactOrder

open Finset

variable {n m : ℕ} [NeZero n] [NeZero m] {G : SimpleGraph (Fin n)}

theorem source_next (o : ContactOrder G m) {r : Fin (2*m)} (h : o.source r ≠ o.source (r+1)) :
    o.siteStart (o.source r + 1) = r + 1 := by
  let i := o.source r
  let a := o.siteStart i
  let b := o.siteStart (i+1)
  have h₁ : (r-a).val < (b-a).val := (o.interval i r).mp rfl
  have h₂ : ¬ (r+1-a).val < (b-a).val := fun he => h ((o.interval i _).mpr he).symm
  have h₃ : (r+1-a).val = (r-a).val+1 := by
    rw [show r+1-a = r-a+1 by abel]
    exact Fin.val_add_one_of_lt' (by omega)
  have he : b-a = r+1-a := Fin.ext (by omega)
  simpa using congrArg (· + a) he

theorem source_step (o : ContactOrder G m) {r : Fin (2*m)} (h : o.source r ≠ o.source (r+1)) :
    o.source (r+1) = o.source r + 1 := by
  rw [← o.source_next h,o.source_start]

theorem target_step (o : ContactOrder G m) {r : Fin (2*m)} (h : o.target r ≠ o.target (r+1)) :
    o.target (r+1) = o.target r + 1 := by
  rw [← o.source_half, ← o.source_half, add_right_comm]
  apply o.source_step
  rwa [add_right_comm, o.source_half, o.source_half]

theorem transition_cover (o : ContactOrder G m) :
    univ.image o.siteStart ∪ univ.image (fun i => o.siteStart i + Word.half m) = univ := by
  ext r
  refine iff_of_true ?_ (mem_univ _)
  rcases o.change r with h | h
  · exact mem_union.mpr (.inl (mem_image.mpr ⟨_,mem_univ _,o.source_change h⟩))
  · exact mem_union.mpr (.inr (mem_image.mpr ⟨_,mem_univ _,o.target_change h⟩))

theorem transition_count (o : ContactOrder G m) :
    (univ.image o.siteStart ∩ univ.image (fun i => o.siteStart i + Word.half m)).card =
      2 * (n-m) := by
  have hinj : Function.Injective (fun i => o.siteStart i + Word.half m) :=
    fun _ _ h => o.start_mono.injective (add_right_cancel h)
  rw [card_inter, o.transition_cover, card_image_of_injective _ o.start_mono.injective,
    card_image_of_injective _ hinj, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  omega

variable (o : ContactOrder G n)

theorem disjoint_starts : Disjoint (univ.image o.siteStart)
    (univ.image (fun i => o.siteStart i + Word.half n)) := by
  rw [disjoint_iff_inter_eq_empty, ← card_eq_zero, o.transition_count, Nat.sub_self, mul_zero]

theorem exclusive (r : Fin (2*n)) :
    o.source (r-1) ≠ o.source r ↔ o.target (r-1) = o.target r := by
  constructor
  · intro hs
    by_contra ht
    exact disjoint_left.mp o.disjoint_starts
      (mem_image.mpr ⟨_,mem_univ _,o.source_change hs⟩)
      (mem_image.mpr ⟨_,mem_univ _,o.target_change ht⟩)
  · exact fun ht => (o.change r).resolve_right (fun h => h ht)

/-- At full count exactly one endpoint advances one site. -/
theorem step (r : Fin (2*n)) :
    (o.source (r+1) = o.source r+1 ∧ o.target (r+1) = o.target r) ∨
    (o.source (r+1) = o.source r ∧ o.target (r+1) = o.target r+1) := by
  have he := o.exclusive (r+1)
  rw [add_sub_cancel_right] at he
  by_cases h : o.source r = o.source (r+1)
  · exact Or.inr ⟨h.symm,o.target_step (fun h' => (he.mpr h') h)⟩
  · exact Or.inl ⟨o.source_step h,(he.mp h).symm⟩

/-- The difference of the endpoint labels makes nearest-neighbor steps. -/
theorem offset_step (r : Fin (2*n)) :
    (o.target (r+1)-o.source (r+1)).val + 1 = (o.target r-o.source r).val ∨
    (o.target (r+1)-o.source (r+1)).val = (o.target r-o.source r).val + 1 := by
  rcases o.step r with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · apply Or.inl
    exact (Thrackle.val_step (by rw [hs,ht]; abel)
      (Thrackle.offset_pos (o.adj r).ne)).symm
  · apply Or.inr
    exact Thrackle.val_step (by rw [hs,ht]; abel) (Thrackle.offset_pos (o.adj (r+1)).ne)

end Erdos1045.ContactOrder
