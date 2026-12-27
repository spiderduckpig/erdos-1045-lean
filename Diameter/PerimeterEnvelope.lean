module

public import Diameter.PerimeterCompensation

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Real Set

/-- At a zero sibling angle the correction vanishes by the convention for real division. -/
def ratio (d w : ℝ) : ℝ := Q d w / sin d

def objective (c d x v : ℝ) : ℝ :=
  D c x v - sin c * ratio d (π / 2 - v)

def tangentSlope (c d x v : ℝ) : ℝ :=
  sin c - x * sin v + sin c * (Qslope d (π / 2 - v) / sin d)

def tangent (c d x v : ℝ) : ℝ :=
  let p := tangentSlope c d x v
  objective c d x v + max (-v * p) ((π / 2 - v) * p)

/-- Upper envelope for short chords, including the sibling compensation. -/
def F (c d x : ℝ) : ℝ := sSup (objective c d x '' Icc c (π / 2))

/-- A single function covers both length regimes. -/
def price (c d x : ℝ) : ℝ := if 1 ≤ x then Mprice c * phi x else F c d x

/-- Support conditions on a pair of angles, allowing the endpoint lags in the grid. -/
structure Pair (c d : ℝ) : Prop where
  left : c ∈ Ico 0 (π / 2)
  right : d ∈ Ico 0 (π / 2)
  sum : c + d ≤ π / 2

variable {c d x v w u y p q : ℝ}

theorem Pair.swap (h : Pair c d) : Pair d c :=
  ⟨h.right, h.left, by rw [add_comm]; exact h.sum⟩

theorem Pair.sin_nonneg (h : Pair c d) : 0 ≤ sin c :=
  sin_nonneg_of_nonneg_of_le_pi h.left.1 (by linarith [h.left.2, pi_pos])

theorem ratio_zero (hd : d ∈ Ico 0 (π / 2)) (hv : d ≤ v) : ratio d v = 0 := by
  rcases hd.1.eq_or_lt with he | hp
  · rw [← he, ratio, sin_zero, div_zero]
  · rw [ratio, Q_zero ⟨hp, hd.2⟩ hv, zero_div]

theorem ratio_nonneg (hd : d ∈ Ico 0 (π / 2)) (hv : 0 ≤ v) : 0 ≤ ratio d v := by
  rcases hd.1.eq_or_lt with he | hp
  · rw [← he, ratio, sin_zero, div_zero]
  · have hh : d ∈ Ioo 0 (π / 2) := ⟨hp, hd.2⟩
    exact div_nonneg (Q_nonneg hh hv) (Mprice_valid hh).sin_pos.le

theorem ratio_tangent (hd : d ∈ Ico 0 (π / 2)) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Qslope d u / sin d * (v - u) ≤ ratio d v - ratio d u := by
  unfold ratio
  rcases hd.1.eq_or_lt with he | hp
  · simp [← he]
  · have hh : d ∈ Ioo 0 (π / 2) := ⟨hp, hd.2⟩
    rw [div_mul_eq_mul_div, ← sub_div]
    exact div_le_div_of_nonneg_right (Q_tangent hh hu hv) (Mprice_valid hh).sin_pos.le

theorem objective_le_D (h : Pair c d) (hv : v ≤ π / 2) :
    objective c d x v ≤ D c x v :=
  sub_le_self _ (mul_nonneg h.sin_nonneg (ratio_nonneg h.right (sub_nonneg.mpr hv)))

theorem objective_self (h : Pair c d) (x : ℝ) : objective c d x c = 0 := by
  rw [objective, ratio_zero h.right (by linarith [h.sum])]
  simp [D]

theorem objective_le_ray (h : Pair c d) (hx : 0 ≤ x) (hv : v ∈ Icc c (π / 2)) :
    objective c d x v ≤ sin c * (π / 2 - c) := by
  refine (objective_le_D h hv.2).trans ?_
  unfold D
  have hm := mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr (cos_anti h.left.1 hv.2 hv.1))
  have h' := mul_le_mul_of_nonneg_left hv.2 h.sin_nonneg
  linarith

theorem F_le (h : Pair c d) {B : ℝ} (hp : ∀ v ∈ Icc c (π / 2), objective c d x v ≤ B) :
    F c d x ≤ B := by
  refine csSup_le ⟨_, c, ⟨le_rfl, h.left.2.le⟩, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hp v hv

theorem le_F (h : Pair c d) (hx : 0 ≤ x) (hv : v ∈ Icc c (π / 2)) :
    objective c d x v ≤ F c d x := by
  refine le_csSup ⟨sin c * (π / 2 - c), ?_⟩ ⟨v, hv, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact objective_le_ray h hx hu

theorem F_nonneg (h : Pair c d) (hx : 0 ≤ x) : 0 ≤ F c d x :=
  (objective_self h x).symm.trans_le (le_F h hx ⟨le_rfl, h.left.2.le⟩)

theorem F_le_ray (h : Pair c d) (hx : 0 ≤ x) :
    F c d x ≤ sin c * (π / 2 - c) :=
  F_le h fun _ hv => objective_le_ray h hx hv

theorem F_convex (h : Pair c d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    F c d (p * x + q * y) ≤ p * F c d x + q * F c d y := by
  apply F_le h
  intro v hv
  have he : objective c d (p * x + q * y) v =
      p * objective c d x v + q * objective c d y v := by
    unfold objective D
    linear_combination (sin c * ratio d (π / 2 - v) - sin c * (v - c)) * hpq
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_F h hx hv) hp)
    (mul_le_mul_of_nonneg_left (le_F h hy hv) hq)

theorem F_near (h : Pair c d) (hc : 0 < c) (hx : 0 < x) (hx' : x ≤ 1)
    (hnear : 1 - 19 / 100 * cos c ^ 2 ≤ x ^ 2) : F c d x ≤ Mprice c * phi x :=
  F_le h fun _ hv => (objective_le_D h hv.2).trans
    (near_price ⟨hc, h.left.2⟩ hx hx' hnear ⟨hc.le.trans hv.1, hv.2⟩)

theorem objective_tangent (h : Pair c d) (hx : 0 ≤ x) (hu : u ∈ Icc 0 (π / 2))
    (hv : v ∈ Icc 0 (π / 2)) :
    objective c d x v ≤ objective c d x u + (v - u) * tangentSlope c d x u := by
  have hc := mul_le_mul_of_nonneg_left (cos_tangent hu hv) hx
  have hh := mul_le_mul_of_nonneg_left
    (ratio_tangent h.right (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2)) h.sin_nonneg
  unfold objective D tangentSlope
  linarith

theorem F_le_tangent (h : Pair c d) (hx : 0 ≤ x) (hu : u ∈ Icc 0 (π / 2)) :
    F c d x ≤ tangent c d x u := by
  apply F_le h
  intro v hv
  have hv0 := h.left.1.trans hv.1
  refine (objective_tangent h hx hu ⟨hv0, hv.2⟩).trans ?_
  unfold tangent
  dsimp only
  apply add_le_add le_rfl
  rcases le_total 0 (tangentSlope c d x u) with hp | hp
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_right (sub_le_sub hv.2 le_rfl) hp)
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_right (by linarith) hp)

theorem price_nonneg (h : Pair c d) (hc : 0 < c) (hx : 0 < x) :
    0 ≤ price c d x := by
  unfold price
  split
  · exact mul_nonneg (Mprice_valid ⟨hc, h.left.2⟩).K_pos.le (phi_nonneg hx)
  · exact F_nonneg h hx.le

theorem compensated_price (h : Pair c d) (hc : 0 < c) (hx : 0 < x) (hv : v ∈ Icc 0 (π / 2)) :
    D c x v + Q c v - sin c * ratio d (π / 2 - v) ≤ price c d x := by
  have hc' : c ∈ Ioo 0 (π / 2) := ⟨hc, h.left.2⟩
  have hr := mul_nonneg h.sin_nonneg (ratio_nonneg h.right (sub_nonneg.mpr hv.2))
  unfold price
  split
  next hx' => exact (sub_le_self _ hr).trans (large_price hc' hx' hv)
  next hx' =>
    rcases le_total v c with hvc | hcv
    · exact (sub_le_self _ hr).trans
        ((small_angle_price hc' (le_of_not_ge hx') ⟨hv.1, hvc⟩).trans (F_nonneg h hx.le))
    · rw [Q_zero hc' hcv, add_zero]
      exact le_F h hx.le ⟨hcv, hv.2⟩

/-- Sibling compensation is valid for the pair, even when either individual
    correction would have the wrong sign. -/
theorem paired_price (h : Pair c d) (hc : 0 < c) (hd : 0 < d)
    (hx : 0 < x) (hy : 0 < y) (hv : 0 ≤ v) (hw : 0 ≤ w) (hvw : v + w ≤ π / 2) :
    sin d * D c x v + sin c * D d y w ≤ sin d * price c d x + sin c * price d c y := by
  have hc' : c ∈ Ioo 0 (π / 2) := ⟨hc, h.left.2⟩
  have hd' : d ∈ Ioo 0 (π / 2) := ⟨hd, h.right.2⟩
  have sc := (Mprice_valid hc').sin_pos
  have sd := (Mprice_valid hd').sin_pos
  have h1 := mul_le_mul_of_nonneg_left (compensated_price h hc hx ⟨hv, by linarith⟩) sd.le
  have h2 := mul_le_mul_of_nonneg_left (compensated_price h.swap hd hy ⟨hw, by linarith⟩) sc.le
  have h3 := mul_le_mul_of_nonneg_left
    (Q_anti hc' hv (show v ≤ π / 2 - w by linarith)) sd.le
  have h4 := mul_le_mul_of_nonneg_left
    (Q_anti hd' hw (show w ≤ π / 2 - v by linarith)) sc.le
  have h5 : sin d * (sin c * ratio d (π / 2 - v)) = sin c * Q d (π / 2 - v) := by
    unfold ratio
    field_simp
  have h6 : sin c * (sin d * ratio c (π / 2 - w)) = sin d * Q c (π / 2 - w) := by
    unfold ratio
    field_simp
  rw [mul_sub, h5] at h1
  rw [mul_sub, h6] at h2
  linarith

end Erdos1045.Perimeter
