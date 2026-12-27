module

public import Diameter.SaturationSineChords

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Chart

open Finset Real

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} (d : Chart z)

def S (K : Finset ℕ) : ℝ := (∑ k ∈ K, d.q k) / 2

def arc (K : Finset ℕ) : ℂ := ∑ k ∈ K, (d.u (k+1) - d.u k)

theorem q_pos_all (k : ℕ) : 0 < d.q k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < n
    · exact d.q_pos k hk
    · have hh := d.q_period (k-n)
      rw [Nat.sub_add_cancel (le_of_not_gt hk)] at hh
      rw [hh]
      exact ih _ (by have := NeZero.ne n; omega)

theorem strict_t : StrictMono d.t :=
  strictMono_nat_of_lt_succ fun k => sub_pos.mp (d.q_pos_all k)

theorem S_nonneg (K : Finset ℕ) : 0 ≤ d.S K :=
  div_nonneg (sum_nonneg fun k _ => (d.q_pos_all k).le) zero_le_two

theorem S_pos {K : Finset ℕ} (h : K.Nonempty) : 0 < d.S K :=
  div_pos (sum_pos (fun k _ => d.q_pos_all k) h) zero_lt_two

variable {a : ℕ} {K : Finset ℕ}

theorem S_half (a : ℕ) : d.S (Ico a (a+n)) = π/2 := by
  rw [S,d.sum_interval (by omega),d.t_period,add_sub_cancel_left]

theorem S_mono {L : Finset ℕ} (hk : K ⊆ L) : d.S K ≤ d.S L := by
  apply div_le_div_of_nonneg_right _ zero_le_two
  exact sum_le_sum_of_subset_of_nonneg hk (fun i _ _ => (d.q_pos_all i).le)

theorem S_le_half (hk : K ⊆ Ico a (a+n)) : d.S K ≤ π/2 :=
  (d.S_mono hk).trans_eq (d.S_half a)

/-- The angle after closing all gaps outside K. -/
def packed (K : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ k ∈ range i, if k ∈ K then d.q k else 0

theorem packed_step (K : Finset ℕ) (k : ℕ) :
    d.packed K (k+1) = d.packed K k + if k ∈ K then d.q k else 0 :=
  sum_range_succ _ k

theorem packed_mono (K : Finset ℕ) : Monotone (d.packed K) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [d.packed_step]
  split
  · exact le_add_of_nonneg_right (d.q_pos_all k).le
  · exact le_of_eq (add_zero _).symm

theorem packed_le (K : Finset ℕ) {i j : ℕ} (h : i ≤ j) :
    d.packed K j - d.packed K i ≤ d.t j - d.t i := by
  have hm : Monotone (fun i => d.t i - d.packed K i) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [d.packed_step]
    split
    · rw [q]
      linarith
    · have := d.strict_t (Nat.lt_succ_self k)
      linarith
  linarith [show d.t i - d.packed K i ≤ d.t j - d.packed K j from hm h]

theorem packed_len {k : ℕ} (hk : k ∈ K) :
    d.packed K (k+1) - d.packed K k = d.t (k+1) - d.t k := by
  rw [d.packed_step,ite_eq_left hk,add_sub_cancel_left,q]

theorem packed_sum (hk : K ⊆ Ico a (a+n)) :
    (∑ i ∈ K, segment (d.packed K i) (d.packed K (i+1))) = segment 0 (2*d.S K) := by
  have hs : K ⊆ range (a+n) := fun _ h => mem_range.mpr (mem_Ico.mp (hk h)).2
  have hz : d.packed K 0 = 0 := by simp [packed]
  have he : d.packed K (a+n) = 2*d.S K := by
    rw [packed,← sum_filter,show ((range (a+n)).filter fun k => k ∈ K) = K from
      Finset.ext fun i => by simp only [mem_filter]; exact and_iff_right_of_imp (@hs i),
      S,mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [sum_subset hs (by
    intro i _ hi
    rw [segment,d.packed_step,ite_eq_right hi,add_zero,sub_self])]
  unfold segment
  rw [sum_range_sub (fun k => ray (d.packed K k)),he,hz]

theorem packed_pair (hk : K ⊆ Ico a (a+n)) {i j : ℕ} (hi : i ∈ K) (hj : j ∈ K)
    (hij : i < j) :
    planeDot (segment (d.t i) (d.t (i+1))) (segment (d.t j) (d.t (j+1))) ≤
    planeDot (segment (d.packed K i) (d.packed K (i+1)))
      (segment (d.packed K j) (d.packed K (j+1))) := by
  have hm := d.strict_t.monotone
  have hl := hm (mem_Ico.mp (hk hi)).1
  have hr := hm (show j+1 ≤ a+n from (mem_Ico.mp (hk hj)).2)
  rw [d.t_period] at hr
  apply dot_compress (hm (Nat.le_succ i)) (hm hij) (hm (Nat.le_succ j)) (by linarith)
    (d.packed_len hi) (d.packed_len hj) (d.packed_mono K hij) (d.packed_le K hij)

/-- Closing the omitted gaps can only increase the squared norm of the
resultant. Compare each pair of chords through its midpoint separation. -/
theorem arc_le (hk : K ⊆ Ico a (a+n)) : ‖d.arc K‖ ≤ 2 * sin (d.S K) := by
  have h₀ := d.S_nonneg K
  have hπ := d.S_le_half hk
  have hseg : ‖segment 0 (2*d.S K)‖ = 2 * sin (d.S K) := by
    rw [norm_segment _ _ (by linarith) (by linarith [pi_pos]),sub_zero,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [← hseg,← d.packed_sum hk,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  change ‖∑ i ∈ K, segment (d.t i) (d.t (i+1))‖ ^ 2 ≤ _
  rw [norm_sum_sq,norm_sum_sq]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rcases lt_trichotomy i j with h|h|h
  · exact d.packed_pair hk hi hj h
  · subst j
    exact (dot_self_segment _ _ _ _ (d.packed_len hi).symm).le
  · rw [dot_swap, dot_swap (segment (d.packed K i) _)]
    exact d.packed_pair hk hj hi h

/-- The full half turn has chord length two. Apply the upper bound to
its complementary set of slots to obtain the matching lower bound. -/
theorem arc_bounds (hk : K ⊆ Ico a (a+n)) :
    2 - 2*cos (d.S K) ≤ ‖d.arc K‖ ∧ ‖d.arc K‖ ≤ 2*sin (d.S K) := by
  refine ⟨?_,d.arc_le hk⟩
  let L := Ico a (a+n) \ K
  have hl : L ⊆ Ico a (a+n) := sdiff_subset
  have hs : d.S L = π/2 - d.S K := by
    rw [← d.S_half a,S,S,S]
    have h := sum_sdiff hk (f := d.q)
    change (∑ k ∈ L, d.q k) + _ = _ at h
    linarith
  have ha : d.arc L + d.arc K = -d.u a - d.u a := by
    unfold arc L
    rw [sum_sdiff hk,sum_Ico_sub d.u (by omega),d.u_neg]
  have he : ‖d.arc L + d.arc K‖ = 2 := by
    rw [ha,show -d.u a - d.u a = (-2 : ℂ)*d.u a by ring,norm_mul,d.norm_u]
    norm_num
  have hu := d.arc_le hl
  rw [hs,sin_pi_div_two_sub] at hu
  linarith [norm_add_le (d.arc L) (d.arc K)]

theorem S_le (hk : K ⊆ Ico a (a+n)) (hd : ‖d.arc K‖ ≤ 1) : d.S K ≤ π/3 := by
  by_contra! h
  have hc := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ π/3 by linarith [pi_pos])
    (show d.S K ≤ π by linarith [d.S_le_half hk,pi_pos]) h
  rw [cos_pi_div_three] at hc
  linarith [(d.arc_bounds hk).1]

end Erdos1045.Sine.Chart
