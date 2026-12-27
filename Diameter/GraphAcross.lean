module

public import Diameter.GraphTransitions
import Diameter.BuildGroup0043

/-! # Source or target starts on opposite open arcs -/

@[expose] public section

namespace Erdos1045.ContactOrder

variable {n m : ℕ} [NeZero n] [NeZero m] {G : SimpleGraph (Fin n)} (o : ContactOrder G m)

/-- A version in linear indices, with witnesses already indexed by sites. -/
theorem crossing_starts (hns : ∀ i, ∃ a b, G.Adj a b ∧ a ≠ i ∧ b ≠ i)
    (a b : Fin (2*m)) (hab : a < b) (hin : ∃ i, a < i ∧ i < b)
    (hout : ∃ j, j < a ∨ b < j) :
    ∃ i j, (a < o.siteStart i ∧ o.siteStart i < b ∧
        (o.siteStart j < a ∨ b < o.siteStart j)) ∨
      (a < o.siteStart i + Word.half m ∧ o.siteStart i + Word.half m < b ∧
        (o.siteStart j + Word.half m < a ∨ b < o.siteStart j + Word.half m)) := by
  obtain ⟨x,hx⟩ := hin
  obtain ⟨y,hy⟩ := hout
  have h₁ : (b-a).val = b.val - a.val := Fin.coe_sub_iff_le.mpr hab.le
  have h₂ := Thrackle.offset_rev hab.ne
  obtain ⟨u,v,hu,hu',hv,hc⟩ := o.crossing hns a b (by omega) (by omega)
  have hi : a < u ∧ u < b := by
    have h := Fin.coe_int_sub_eq_ite u a
    split_ifs at h <;> omega
  have hj : v < a ∨ b < v := by
    have h := Fin.coe_int_sub_eq_ite v a
    split_ifs at h <;> omega
  rcases hc with ⟨h,h'⟩ | ⟨h,h'⟩
  · refine ⟨o.source u,o.source v,.inl ?_⟩
    rw [o.source_change h, o.source_change h']
    exact ⟨hi.1,hi.2,hj⟩
  · refine ⟨o.target u,o.target v,.inr ?_⟩
    rw [o.target_change h, o.target_change h']
    exact ⟨hi.1,hi.2,hj⟩

end Erdos1045.ContactOrder
