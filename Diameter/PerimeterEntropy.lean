module

public import Diameter.PerimeterBoundary
public import Diameter.PerimeterFlow

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Real Finset

/-- The one-variable price test on a receiving row. -/
def Rows (n : ℕ) (A : ℕ → ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ b ∈ layers n, ∀ x : ℝ, 0 < x →
    row n A b (fun l => price (angle n l) (angle n b) x) ≤ r * weight n b * phi x

/-- An order certificate depends only on the order and the permitted price coefficient. -/
def Certified (n : ℕ) (r : ℝ) : Prop := ∃ A, Flow n A ∧ Rows n A r

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {R r : ℝ} {b l : ℕ} {A : ℕ → ℕ → ℝ}

/-- Total price of one child type. -/
def cost (z : Fin n → ℂ) (R : ℝ) (b l : ℕ) : ℝ :=
  ∑ i, price (angle n l) (angle n b) (X z R b i)

theorem cost_nonneg (hz : Function.Injective z) (hR : 0 < R) (hb : 0 < b) (hl : 0 < l)
    (hk : b + l ≤ n / 2) : 0 ≤ cost z R b l :=
  sum_nonneg fun i _ => price_nonneg (pair_of_split hb hl hk) (angle_pos hl)
    (X_pos hz hR hb (by omega) i)

theorem cost_row (hz : Function.Injective z) (hR : 0 < R) (hrows : Rows n A r) (hb : b ∈ layers n) :
    row n A b (cost z R b) ≤ r * weight n b * V z R b := by
  unfold row cost V
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  obtain ⟨hb₁, hb₂⟩ := mem_layers.mp hb
  exact sum_le_sum fun i _ => hrows b hb _ (X_pos hz hR hb₁ hb₂ i)

theorem child_nonneg (hz : Function.Injective z) (hR : 0 < R) (hb : 0 < b) (hl : 0 < l)
    (hk : b + l ≤ n / 2) :
    0 ≤ sin (angle n b) * (cos (angle n l) * max (Y z R b) 0 + cost z R b l) := by
  have hp := pair_of_split hb hl hk
  have hc := (Mprice_valid ⟨angle_pos hl, hp.left.2⟩).cos_pos
  exact mul_nonneg hp.swap.sin_nonneg (add_nonneg
    (mul_nonneg hc.le (le_max_right _ _)) (cost_nonneg hz hR hb hl hk))

theorem raise_child (z : Fin n → ℂ) (R : ℝ) (hb : 0 < b) (hl : 0 < l) (hk : b + l ≤ n / 2) :
    sin (angle n b) * (cos (angle n l) * Y z R b + cost z R b l) ≤
    sin (angle n b) * (cos (angle n l) * max (Y z R b) 0 + cost z R b l) := by
  have hp := pair_of_split hb hl hk
  have hc := (Mprice_valid ⟨angle_pos hl, hp.left.2⟩).cos_pos
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le) le_rfl) hp.swap.sin_nonneg

theorem split_positive (ho : BoundaryOrder z) (hz : Function.Injective z)
    (hR : 0 < R) (hb : 0 < b) (hl : 0 < l) (hk : b + l ≤ n / 2) :
    sin (angle n (b + l)) * max (Y z R (b + l)) 0 ≤
    sin (angle n b) * (cos (angle n l) * max (Y z R b) 0 + cost z R b l) +
    sin (angle n l) * (cos (angle n b) * max (Y z R l) 0 + cost z R l b) := by
  rcases le_total (Y z R (b + l)) 0 with hy | hy
  · rw [max_eq_right hy, mul_zero]
    exact add_nonneg (child_nonneg hz hR hb hl hk) (child_nonneg hz hR hl hb (by omega))
  · rw [max_eq_left hy]
    obtain ⟨B, h⟩ := exists_lift ho hz (by omega) hk
    exact (split_price hz hR hb hl hk h).trans (add_le_add
      (raise_child z R hb hl hk) (raise_child z R hl hb (by omega)))

/-- Monotone weights are applied after splitting. Taking positive parts makes
    the same mass certificate valid for every decreasing family of layer weights. -/
theorem weighted_moments (ho : BoundaryOrder z) (hz : Function.Injective z) (hR : 0 < R)
    (hY : Y z R 1 = 0) (hcert : Certified n r) (e : ℕ → ℝ)
    (he : ∀ k ∈ layers n, 0 ≤ e k) (he' : AntitoneOn e (layers n : Set ℕ)) :
    (∑ k ∈ layers n, e k * weight n k * Y z R k) ≤
    r * (∑ k ∈ layers n, e k * weight n k * V z R k) := by
  obtain ⟨A, h, hr⟩ := hcert
  have hflow := h.transfer e (fun k => max (Y z R k) 0) (cost z R) he he'
    (fun _ _ => le_max_right _ _) (by simp [hY])
    (fun _ hb _ hl => child_nonneg hz hR (mem_layers.mp hb).1 (mem_layers.mp hl).1)
    (fun _ hb _ hl => split_positive ho hz hR (mem_layers.mp hb).1 (mem_layers.mp hl).1)
  refine le_trans ?_ (hflow.trans ?_)
  · exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (le_max_left _ _) (mul_nonneg (he k hk) (weight_pos n k).le)
  · rw [Finset.mul_sum]
    refine sum_le_sum fun k hk => ?_
    exact (mul_le_mul_of_nonneg_left (cost_row hz hR hr hk) (he k hk)).trans_eq (by ring)

/-- Chord entropy for arbitrary nonnegative decreasing layer weights. -/
theorem weighted_entropy (ho : BoundaryOrder z) (hz : Function.Injective z) (hR : 0 < R)
    (hY : Y z R 1 = 0) (hcert : Certified n r) (e : ℕ → ℝ)
    (he : ∀ k ∈ layers n, 0 ≤ e k) (he' : AntitoneOn e (layers n : Set ℕ)) :
    (∑ k ∈ layers n, e k * weight n k * (∑ i, log (X z R k i))) ≤
    -(1 - r) * (∑ k ∈ layers n, e k * weight n k * V z R k) := by
  simp_rw [log_sum_eq, mul_sub, sum_sub_distrib]
  linarith [weighted_moments ho hz hR hY hcert e he he']

theorem entropy (ho : BoundaryOrder z) (hz : Function.Injective z) (hR : 0 < R)
    (hY : Y z R 1 = 0) (hcert : Certified n r) :
    (∑ k ∈ Icc 1 (n / 2), weight n k * (∑ i, log (X z R k i))) ≤
    -(1 - r) * (∑ k ∈ Icc 1 (n / 2), weight n k * V z R k) := by
  simpa only [one_mul, layers] using weighted_entropy ho hz hR hY hcert (fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ _ _ _ => le_rfl)

theorem log_nonpos (ho : BoundaryOrder z) (hz : Function.Injective z) (hR : 0 < R)
    (hY : Y z R 1 = 0) (hcert : Certified n r) (hr : r ≤ 1) :
    (∑ k ∈ Icc 1 (n / 2), weight n k * (∑ i, log (X z R k i))) ≤ 0 := by
  refine (entropy ho hz hR hY hcert).trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr hr)) ?_)
  exact sum_nonneg fun k hk => mul_nonneg (weight_pos n k).le
    (V_nonneg hz hR (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)

end Erdos1045.Perimeter
