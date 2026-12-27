module

public import Diameter.SaturationSineGap

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Chart.Path

open Finset Real

variable {n m : ℕ} [NeZero n] {z : Fin n → ℂ} {d : Chart z} (p : d.Path m)
variable {a b i j : ℕ} {A : Finset ℕ}

/-- Starting angle of a selected slot after restoring the gaps in A. -/
def phase (A : Finset ℕ) (i : ℕ) : ℝ :=
  (∑ k ∈ range i, d.q (p.l k)) + 2 * ∑ j ∈ A with j ≤ i, d.S (p.gap j)

def piece (A : Finset ℕ) (i : ℕ) : ℂ :=
  segment (p.phase A i) (p.phase A i + d.q (p.l i))

def resultant (A : Finset ℕ) : ℂ := ∑ i ∈ range m, p.piece A i

theorem phase_nonneg (A : Finset ℕ) (i : ℕ) : 0 ≤ p.phase A i :=
  add_nonneg (sum_nonneg fun _ _ => (d.q_pos_all _).le)
    (mul_nonneg zero_le_two (sum_nonneg fun _ _ => d.S_nonneg _))

theorem phase_zero (hA : A ⊆ p.missing) : p.phase A 0 = 0 := by
  have he : (A.filter (· ≤ 0)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    exact ((p.mem_missing.mp (hA hj)).1.1).not_ge h
  rw [phase,he]
  simp

theorem span_eq (hab : a ≤ b) (hb : b ≤ m) :
    2 * d.S (p.U a b) = (∑ i ∈ range b, d.q (p.l i)) - ∑ i ∈ range a, d.q (p.l i) := by
  rw [S,p.sum_U _ a hb,← sum_range_add_sum_Ico _ hab,add_sub_cancel_left]
  ring

theorem phase_diff (A : Finset ℕ) (hab : a ≤ b) (hb : b ≤ m) :
    p.phase A b - p.phase A a = 2 * d.S (p.U a b) +
      2 * ∑ k ∈ A with a < k ∧ k ≤ b, d.S (p.gap k) := by
  have he : (∑ k ∈ A with k ≤ b, d.S (p.gap k)) - (∑ k ∈ A with k ≤ a, d.S (p.gap k)) =
      ∑ k ∈ A with a < k ∧ k ≤ b, d.S (p.gap k) := by
    simp only [sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> first | omega | ring
  rw [phase,phase,← he,p.span_eq hab hb]
  ring

theorem phase_step (A : Finset ℕ) (hi : i < m) :
    p.phase A (i+1) = p.phase A i + d.q (p.l i) +
      if i+1 ∈ A then 2 * d.S (p.gap (i+1)) else 0 := by
  have he := p.phase_diff A (Nat.le_succ i) hi
  have hh : (A.filter fun k => i < k ∧ k ≤ i+1) =
      if i+1 ∈ A then {i+1} else ∅ := by
    ext k
    split <;> simp only [mem_filter,mem_singleton,notMem_empty] <;> constructor
    · rintro ⟨_,h⟩
      omega
    · intro h
      subst k
      exact ⟨by assumption,by omega⟩
    · rintro ⟨hk,h⟩
      have : k = i+1 := by omega
      subst k
      contradiction
    · tauto
  have hI : Ico i i.succ = {i} := by ext k; rw [mem_Ico,mem_singleton]; omega
  rw [hh,S,p.sum_U _ _ hi,hI,sum_singleton] at he
  split_ifs at * <;> simp only [sum_singleton,sum_empty] at he <;> linarith

theorem phase_insert (A : Finset ℕ) (hj : j ∉ A) (i : ℕ) :
    p.phase (insert j A) i = p.phase A i + if j ≤ i then 2 * d.S (p.gap j) else 0 := by
  simp only [phase,sum_filter,sum_insert hj]
  split <;> ring

theorem phase_full (hi : i < m) : p.phase p.missing i = d.t (p.l i) - d.t (p.l 0) := by
  induction i with
  | zero => rw [p.phase_zero (Subset.rfl),sub_self]
  | succ i ih =>
    rw [p.phase_step _ (by omega),ih (by omega)]
    have hg := p.gap_eq (Nat.succ_pos i) hi
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel] at hg
    split
    · rw [hg,q]
      ring
    next h =>
      have hz := p.gap_zero (i := i+1) (Nat.succ_pos i) hi h
      rw [q]
      linarith

theorem phase_le (hA : A ⊆ p.missing) (hi : i < m) :
    p.phase A i + d.q (p.l i) ≤ π := by
  have ht : p.phase A i ≤ p.phase p.missing i := by
    unfold phase
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hA)
        (fun k _ _ => d.S_nonneg _)) zero_le_two)
  rw [p.phase_full hi] at ht
  have he := d.strict_t.monotone (show p.l i + 1 ≤ p.l 0 + n from p.span i hi)
  rw [d.t_period] at he
  rw [q]
  linarith

theorem resultant_empty : p.resultant ∅ = segment 0 (2 * d.S (p.U 0 m)) := by
  have h (i : ℕ) (hi : i ∈ range m) :
      p.piece ∅ i = ray (p.phase ∅ (i+1)) - ray (p.phase ∅ i) := by
    rw [piece,segment,p.phase_step _ (mem_range.mp hi)]
    simp
  rw [resultant,sum_congr rfl h,sum_range_sub (fun i => ray (p.phase ∅ i)),
    p.phase_zero (empty_subset _),segment]
  simp [phase,p.span_eq (a := 0) (b := m) (Nat.zero_le _) le_rfl]

theorem resultant_full : p.resultant p.missing =
    ray (-d.t (p.l 0)) * d.arc (p.U 0 m) := by
  rw [resultant,arc,p.sum_U _ 0 le_rfl,Nat.Ico_zero_eq_range,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [piece,segment,p.phase_full (mem_range.mp hi),q,mul_sub]
  change _ = ray _ * ray _ - ray _ * ray _
  rw [← ray_add,← ray_add]
  congr 2 <;> ring

theorem norm_resultant_full : ‖p.resultant p.missing‖ =
    ‖d.point (p.B m) - d.point (p.B 0)‖ := by
  rw [p.resultant_full,norm_mul,norm_ray,one_mul,p.arc_norm (Nat.zero_le _) le_rfl]

end Erdos1045.Sine.Chart.Path
