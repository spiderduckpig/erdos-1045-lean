module

public import Diameter.GraphOrder

/-! # Telescoping along the source and target runs of the force polygon -/

@[expose] public section

namespace Erdos1045

open Finset

variable {l n m : ℕ} [NeZero l] [NeZero n] [NeZero m]
  {A : Type*} [AddCommGroup A] {G : SimpleGraph (Fin n)}

theorem sum_cyclic_interval (H : Fin l → A) (a b : Fin l) :
    (∑ r, if (r-a).val < (b-a).val then H (r+1) - H r else 0) = H b - H a := by
  generalize he : (b-a).val = d
  induction d generalizing b with
  | zero =>
    have hba : b = a := sub_eq_zero.mp (Fin.ext he)
    simp [hba]
  | succ t ih =>
    have hv : (b-1-a).val = t := by
      have h := Thrackle.val_step (x := b-1-a) (y := b-a) (by abel) (by omega)
      omega
    have hstep (r : Fin l) :
        (if (r-a).val < t+1 then H (r+1)-H r else 0) =
        (if (r-a).val < t then H (r+1)-H r else 0) +
        (if r = b-1 then H b - H (b-1) else 0) := by
      by_cases hr : r = b-1
      · subst r
        simp [hv]
      have hne : (r-a).val ≠ t := by
        intro he'
        have heq : r-a = b-1-a := Fin.ext (he'.trans hv.symm)
        exact hr (by simpa using congrArg (· + a) heq)
      rw [ite_eq_right hr,add_zero]
      split_ifs <;> first | rfl | omega
    simp_rw [hstep]
    rw [sum_add_distrib,ih (b-1) hv,sum_ite_eq',ite_eq_left (mem_univ _)]
    abel

namespace ContactOrder

variable (o : ContactOrder G m)

theorem target_interval (i : Fin n) (r : Fin (2*m)) :
    o.target r = i ↔
      (r-(o.siteStart i+Word.half m)).val <
      (o.siteStart (i+1)+Word.half m-(o.siteStart i+Word.half m)).val := by
  rw [← o.source_half, o.interval, add_sub_add_right_eq_sub,
    show r-(o.siteStart i+Word.half m) = r+Word.half m-o.siteStart i by
      rw [show r-(o.siteStart i+Word.half m) = r+(-Word.half m)-o.siteStart i by abel,
        Word.neg_half]]

theorem source_sum (H : Fin (2*m) → A) (i : Fin n) :
    (∑ r, if o.source r = i then H (r+1)-H r else 0) =
      H (o.siteStart (i+1)) - H (o.siteStart i) := by
  simp_rw [o.interval]
  exact sum_cyclic_interval H _ _

theorem target_sum (H : Fin (2*m) → A) (i : Fin n) :
    (∑ r, if o.target r = i then H (r+1)-H r else 0) =
      H (o.siteStart (i+1)+Word.half m) - H (o.siteStart i+Word.half m) := by
  simp_rw [o.target_interval]
  exact sum_cyclic_interval H _ _

end ContactOrder
end Erdos1045
