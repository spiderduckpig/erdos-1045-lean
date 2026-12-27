module

public import Diameter.Defs
public import Diameter.PerimeterEntropy
public import Diameter.OddProduct

/-!
# A shifted bound for chord entropy

In a split of layer b+l, a child b is at least one layer earlier. Thus the
moment at b is charged at its own weight, but the entropy at b need only
be charged at the weight of b+1. In particular, for a prefix ending at k,
the entire entropy of layer k is retained, even at price coefficient one.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Real Finset

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {R r : ℝ} {b l : ℕ}
variable {e : ℕ → ℝ}

private theorem shift_child (hz : Function.Injective z) (hR : 0 < R)
    (he : Antitone e) (hb : 0 < b) (hl : 0 < l) (hk : b + l ≤ n / 2) :
    e (b + l) * (sin (angle n b) * (cos (angle n l) * max (Y z R b) 0 + cost z R b l)) ≤
      sin (angle n b) * (cos (angle n l) * (e b * max (Y z R b) 0) +
        e (b + 1) * cost z R b l) := by
  have hp := pair_of_split hb hl hk
  have hc := (Mprice_valid ⟨angle_pos hl, hp.left.2⟩).cos_pos
  rw [mul_left_comm, mul_add, mul_left_comm (e (b + l)) (cos (angle n l))]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (he (by omega)) (le_max_right _ _)) hc.le)
    (mul_le_mul_of_nonneg_right (he (by omega)) (cost_nonneg hz hR hb hl hk)))
    hp.swap.sin_nonneg

/-- A nonincreasing multiplier permits shifting the entropy weight by one
layer, without changing the certificate or the weight on the moment. -/
theorem shifted_weighted_moments (ho : BoundaryOrder z) (hz : Function.Injective z)
    (hR : 0 < R) (hY : Y z R 1 = 0) (hcert : Certified n r)
    (e : ℕ → ℝ) (he : ∀ k, 0 ≤ e k) (ha : Antitone e) :
    (∑ k ∈ layers n, e k * weight n k * Y z R k) ≤
      r * ∑ k ∈ layers n, e (k + 1) * weight n k * V z R k := by
  obtain ⟨A, h, hr⟩ := hcert
  let W (k : ℕ) := e k * max (Y z R k) 0
  let P (k l : ℕ) := e (k + 1) * cost z R k l
  have hP (b : ℕ) (hb : b ∈ layers n) (l : ℕ) (hl : l ∈ layers n) (hk : b + l ≤ n / 2) :
      0 ≤ sin (angle n b) * (cos (angle n l) * W b + P b l) := by
    have hb' := (mem_layers.mp hb).1
    have hl' := (mem_layers.mp hl).1
    exact (mul_nonneg (he (b+l)) (child_nonneg hz hR hb' hl' hk)).trans
      (shift_child hz hR ha hb' hl' hk)
  have hstep (b : ℕ) (hb : b ∈ layers n) (l : ℕ) (hl : l ∈ layers n) (hk : b + l ≤ n / 2) :
      sin (angle n (b + l)) * W (b + l) ≤
        sin (angle n b) * (cos (angle n l) * W b + P b l) +
        sin (angle n l) * (cos (angle n b) * W l + P l b) := by
    have hb' := (mem_layers.mp hb).1
    have hl' := (mem_layers.mp hl).1
    have ht := mul_le_mul_of_nonneg_left (split_positive ho hz hR hb' hl' hk) (he (b + l))
    rw [mul_left_comm, mul_add] at ht
    have h' := shift_child hz hR ha hl' hb' (show l + b ≤ n / 2 by omega)
    rw [Nat.add_comm l b] at h'
    exact ht.trans (add_le_add (shift_child hz hR ha hb' hl' hk) h')
  have hflow := h.transfer (fun _ => 1) W P (fun _ _ => zero_le_one)
    (fun _ _ _ _ _ => le_rfl) (fun k _ => mul_nonneg (he k) (le_max_right _ _))
    (by simp [W, hY]) hP hstep
  simp only [one_mul] at hflow
  refine le_trans ?_ (hflow.trans ?_)
  · refine sum_le_sum fun k _ => ?_
    unfold W
    rw [mul_assoc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_max_left _ _) (he k)) (weight_pos n k).le
  · rw [Finset.mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hrow : row n A k (P k) = e (k + 1) * row n A k (cost z R k) := by
      rw [row, row, Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by unfold P; ring
    rw [hrow]
    exact (mul_le_mul_of_nonneg_left (cost_row hz hR hr hk) (he _)).trans_eq (by ring)

theorem shifted_weighted_entropy (ho : BoundaryOrder z) (hz : Function.Injective z)
    (hR : 0 < R) (hY : Y z R 1 = 0) (hcert : Certified n r)
    (e : ℕ → ℝ) (he : ∀ k, 0 ≤ e k) (ha : Antitone e) :
    (∑ k ∈ layers n, e k * weight n k * (∑ i, log (X z R k i))) ≤
      -∑ k ∈ layers n, (e k - r * e (k + 1)) * weight n k * V z R k := by
  simp_rw [log_sum_eq, mul_sub, sum_sub_distrib, sub_mul, sum_sub_distrib]
  have ht := shifted_weighted_moments ho hz hR hY hcert e he ha
  rw [Finset.mul_sum] at ht
  simp only [mul_assoc] at ht ⊢
  linarith only [ht]

/-- A prefix can spend only entropy from strictly shorter layers. -/
theorem prefix_moments (ho : BoundaryOrder z) (hz : Function.Injective z)
    (hR : 0 < R) (hY : Y z R 1 = 0) (hcert : Certified n r)
    (K : ℕ) (hK : K ≤ n / 2) :
    (∑ k ∈ Icc 1 K, weight n k * Y z R k) ≤
      r * ∑ k ∈ Ico 1 K, weight n k * V z R k := by
  let e (k : ℕ) : ℝ := if k ≤ K then 1 else 0
  have he (k : ℕ) : 0 ≤ e k := by unfold e; split <;> simp
  have ha : Antitone e := by
    intro i j hij
    unfold e
    split_ifs <;> first | omega | simp
  have ht := shifted_weighted_moments ho hz hR hY hcert e he ha
  have h₁ : (layers n).filter (fun k => k ≤ K) = Icc 1 K := by
    ext k
    simp only [mem_filter, mem_layers, mem_Icc]
    omega
  have h₂ : (layers n).filter (fun k => k + 1 ≤ K) = Ico 1 K := by
    ext k
    simp only [mem_filter, mem_layers, mem_Ico]
    omega
  rw [← h₁, ← h₂, sum_filter, sum_filter]
  simpa only [e, ite_mul, one_mul, zero_mul] using ht

end Erdos1045.Perimeter
