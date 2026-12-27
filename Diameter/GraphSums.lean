module

public import Diameter.GraphOrder
import Diameter.BuildAfterGraphHub

/-! # Summing a supported array over its ordered contacts -/

@[expose] public section

namespace Erdos1045.ContactOrder

open Finset

variable {n m : ℕ} [NeZero n] [NeZero m]
  {G : SimpleGraph (Fin n)} {A : Type*} [AddCommMonoid A] (o : ContactOrder G m)

theorem sum_eq (f : Fin n → Fin n → A) (hf : ∀ i j, ¬ G.Adj i j → f i j = 0) :
    (∑ r, f (o.source r) (o.target r)) = ∑ i, ∑ j, f i j := by
  classical
  let S := (univ : Finset (Fin n × Fin n)).filter fun p => G.Adj p.1 p.2
  calc
    _ = ∑ p ∈ S, f p.1 p.2 := by
      refine sum_bij (fun r _ => (o.source r,o.target r)) ?_ ?_ ?_ ?_
      · intro r _
        exact mem_filter.mpr ⟨mem_univ _,o.adj r⟩
      · exact fun _ _ _ _ h => o.inj h
      · intro p hp
        obtain ⟨r,hr,hr'⟩ := o.complete _ _ (mem_filter.mp hp).2
        exact ⟨r,mem_univ _,Prod.ext hr hr'⟩
      · exact fun _ _ => rfl
    _ = ∑ p : Fin n × Fin n, f p.1 p.2 := by
      apply sum_subset (subset_univ _)
      intro p hp h
      exact hf _ _ fun he => h (mem_filter.mpr ⟨hp,he⟩)
    _ = _ := Fintype.sum_prod_type _

theorem sum_source_eq (f : Fin n → Fin n → A) (hf : ∀ i j, ¬ G.Adj i j → f i j = 0)
    (i : Fin n) :
    (∑ r, if o.source r = i then f (o.source r) (o.target r) else 0) = ∑ j, f i j := by
  have h := o.sum_eq (fun a b => if a = i then f a b else 0)
    (fun a b hn => by simp [hf _ _ hn])
  rw [sum_comm] at h
  simpa using h

theorem sum_target_eq (f : Fin n → Fin n → A) (hf : ∀ i j, ¬ G.Adj i j → f i j = 0)
    (i : Fin n) :
    (∑ r, if o.target r = i then f (o.source r) (o.target r) else 0) = ∑ j, f j i := by
  simpa using o.sum_eq (fun a b => if b = i then f a b else 0)
    (fun a b hn => by simp [hf _ _ hn])

end Erdos1045.ContactOrder
