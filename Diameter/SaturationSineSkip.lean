module

public import Diameter.SaturationSineLoss
public import Diameter.ConvexOptimal

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Real Fin.NatCast

theorem rotate_norm_sq (v w : ℂ) (G : ℝ) :
    ‖v+w‖^2 - ‖v+w*ray G‖^2 = 2 * (planeDot v w - planeDot v (w * ray G)) := by
  have he (x y : ℂ) : ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 + 2*planeDot x y := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,planeDot]
    ring
  rw [he,he,norm_mul,norm_ray,mul_one]
  ring

theorem dot_sums {α β : Type*} (A : Finset α) (B : Finset β) (f : α → ℂ) (g : β → ℂ) :
    planeDot (∑ i ∈ A, f i) (∑ j ∈ B, g j) =
      ∑ i ∈ A, ∑ j ∈ B, planeDot (f i) (g j) := by
  simp only [planeDot,Complex.re_sum,Complex.im_sum,sum_add_distrib,sum_mul,mul_sum]
  congr 1 <;> exact sum_comm

namespace Chart

variable {n m : ℕ} [NeZero n] {z : Fin n → ℂ} {d : Chart z}

theorem point_injective (d : Chart z) : Function.Injective d.point := by
  intro i j he
  have hne : d.scale ≠ 0 := norm_ne_zero_iff.mp (by rw [d.scale_norm]; norm_num)
  have he' : z (d.ccw i) - d.origin = z (d.ccw j) - d.origin := (div_left_inj' hne).mp he
  have h : (z ∘ d.ccw) i = (z ∘ d.ccw) j := by
    simpa only [sub_add_cancel,Function.comp_apply] using congrArg (· + d.origin) he'
  by_contra hij
  have hcard : ({i,j} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
    rw [card_insert_of_notMem (by simp [hij]),card_singleton,card_univ,Fintype.card_fin]
    exact d.h_min.trans d.h_le
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card hcard
  simp only [mem_insert,mem_singleton,not_or] at hk
  have ht := d.boundary.orient_ne hij (Ne.symm hk.2) (Ne.symm hk.1)
  rw [orient,h,sub_self] at ht
  simp [planeDet] at ht

namespace Path

variable (p : d.Path m) {A : Finset ℕ} {j : ℕ}

/-- One insertion changes the squared norm exactly by the sum of its
cross losses times the square of the unbroken chord length. -/
theorem change_eq (hj : j ≤ m) (hnew : j ∉ A) :
    ‖p.resultant A‖^2 - ‖p.resultant (insert j A)‖^2 =
      (2*sin (d.S (p.U 0 m)))^2 * p.changeLoss A j := by
  rw [p.split_resultant A hj,p.insert_resultant hj hnew,rotate_norm_sq,
    sum_mul,dot_sums,dot_sums,← sum_sub_distrib,mul_sum,changeLoss,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [← sum_sub_distrib,mul_sum,mul_sum]
  exact sum_congr rfl fun _ hs => p.term_eq hr hs

/-- Total relative loss in a specified order, starting with cuts A. -/
def totalLoss (p : d.Path m) : Finset ℕ → List ℕ → ℝ
  | _, [] => 0
  | A, j::js => p.changeLoss A j + totalLoss p (insert j A) js

def T (order : List ℕ) : ℝ := p.totalLoss ∅ order

theorem telescope (order : List ℕ) (hA : A ⊆ p.missing)
    (hn : order.Nodup) (hc : ∀ j ∈ order, j ∈ p.missing ∧ j ∉ A) :
    ‖p.resultant A‖^2 - ‖p.resultant (A ∪ order.toFinset)‖^2 =
      (2*sin (d.S (p.U 0 m)))^2 * p.totalLoss A order ∧
    0 ≤ p.totalLoss A order ∧ (order ≠ [] → 0 < p.totalLoss A order) := by
  induction order generalizing A with
  | nil => simp [totalLoss]
  | cons j js ih =>
    obtain ⟨hj,hnew⟩ := hc j (by simp)
    obtain ⟨hj',hn'⟩ := List.nodup_cons.mp hn
    have hsub : insert j A ⊆ p.missing := insert_subset hj hA
    have htail (i) (hi : i ∈ js) : i ∈ p.missing ∧ i ∉ insert j A := by
      obtain ⟨h,h'⟩ := hc i (List.mem_cons_of_mem j hi)
      exact ⟨h,fun he => (mem_insert.mp he).elim (fun e => hj' (e ▸ hi)) h'⟩
    obtain ⟨hh,h₀,_⟩ := ih hsub hn' htail
    have hstep := p.change_eq (p.mem_missing.mp hj).1.2.le hnew
    have hpos := add_pos_of_pos_of_nonneg (p.changeLoss_pos hA hj hnew) h₀
    have he : A ∪ (j::js).toFinset = insert j A ∪ js.toFinset := by
      ext i
      simp
    rw [he,totalLoss,mul_add]
    exact ⟨by linarith only [hh,hstep],hpos.le,fun _ => hpos⟩

theorem start_norm : ‖p.resultant ∅‖ = 2 * sin (d.S (p.U 0 m)) := by
  have h₀ := d.S_nonneg (p.U 0 m)
  have hπ := p.S_le (Nat.zero_le m) le_rfl
  rw [p.resultant_empty,norm_segment _ _ (by linarith) (by linarith [pi_pos]),
    sub_zero,mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem open_chord (hm : 0 < m) (hmn : m < n) :
    0 < ‖d.point (p.B m) - d.point (p.B 0)‖ := by
  refine norm_pos_iff.mpr (sub_ne_zero.mpr (d.point_injective.ne ?_))
  intro he
  have h := congrArg Fin.val (add_left_cancel (show d.index (p.l 0) + (m : Fin n) =
    d.index (p.l 0) + ((0 : ℕ) : Fin n) from he))
  rw [Fin.val_cast_of_lt hmn,Nat.cast_zero,Fin.val_zero] at h
  exact hm.ne' h

/-- The skipped-gap identity for any permutation of the missing gaps.
The empty list gives zero loss. A proper nonempty path has loss below one. -/
theorem skipped (hm : 0 < m) (hmn : m < n) (order : List ℕ)
    (hn : order.Nodup) (hc : order.toFinset = p.missing) :
    ‖d.point (p.B m) - d.point (p.B 0)‖^2 =
      (2*sin (d.S (p.U 0 m)))^2 * (1 - p.T order) ∧
    0 ≤ p.T order ∧ p.T order < 1 ∧ (order ≠ [] → 0 < p.T order) := by
  have h : ∀ j ∈ order, j ∈ p.missing ∧ j ∉ (∅ : Finset ℕ) := by
    intro j hj
    exact ⟨by rwa [← hc,List.mem_toFinset],notMem_empty _⟩
  obtain ⟨he,h₀,hpos⟩ := p.telescope order (empty_subset _) hn h
  rw [hc,empty_union,p.norm_resultant_full,p.start_norm] at he
  unfold T
  refine ⟨by linarith only [he],h₀,?_,hpos⟩
  by_contra! hge
  have hle := mul_le_mul_of_nonneg_left hge (sq_nonneg (2*sin (d.S (p.U 0 m))))
  have hp := pow_pos (p.open_chord hm hmn) 2
  linarith only [he,hle,hp]

end Path

end Chart

end Erdos1045.Sine
