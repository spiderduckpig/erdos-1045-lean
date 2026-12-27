module

public import Diameter.PerimeterSample
public import Diameter.PerimeterTangent

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green.Support

open Real Set

variable {u s t : ℝ}

theorem deriv_H (u : ℝ) (ht : 0 < t) (ht' : t ≤ π/2) :
    HasDerivAt (H u) (P' t + 3*u*cos (3*t)) t := by
  have hi := (hasDerivAt_id' t).const_mul 3
  refine ((hasDerivAt_P ht ht').add (hi.sin.const_mul u)).congr_deriv ?_
  ring

theorem deriv_A (u : ℝ) (ht : 0 < t) (ht' : t ≤ π/2) :
    HasDerivAt (A u) (H u t) t := by
  have hs := green_sin_pos ht ht'
  have hi := (hasDerivAt_id' t).const_mul 3
  have hl := ((hasDerivAt_sin t).const_mul 2).log (by positivity)
  have hc := ((hasDerivAt_id' t).const_sub (π/2)).mul (hasDerivAt_cos t)
  refine ((((hi.sin.sub (hi.cos.const_mul u)).div_const 3).add
    ((hasDerivAt_sin t).mul (hl.const_add 1))).add hc).congr_deriv ?_
  unfold H P K
  field_simp
  ring

theorem deriv_H' (u : ℝ) (ht : 0 < t) (ht' : t ≤ π/2) :
    HasDerivAt (fun x => P' x + 3*u*cos (3*x)) (P'' t - 9*u*sin (3*t)) t := by
  have hi := (hasDerivAt_id' t).const_mul 3
  refine ((hasDerivAt_P' ht ht').add (hi.cos.const_mul (3*u))).congr_deriv ?_
  ring

theorem signed_lower (ht : 0 < t) (ht' : t ≤ π/2) (hu : |u| ≤ 1) (hs : s = 1 ∨ s = -1)
    {d : ℝ} (hd : 0 < d) (h : d ≤ sin t) :
    -(20 + 1/d^2) ≤ s * (P'' t - 9*u*sin (3*t)) := by
  have hm : |u * sin (3*t)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (abs_sin_le_one _)
  rcases hs with rfl | rfl
  · linarith only [(abs_le.mp hm).2, P''_lower ht ht' hd h]
  · linarith only [(abs_le.mp hm).1, P''_upper ht ht', show 0 ≤ 1/d^2 by positivity]

variable {p q : ℚ}

theorem node_mono (hpq : p ≤ q) : node p ≤ node q :=
  mul_le_mul_of_nonneg_right (Rat.cast_le.mpr hpq) (by positivity)

theorem node_pos (hp : 0 < p) : 0 < node p :=
  mul_pos (Rat.cast_pos.mpr hp) (by positivity)

theorem node_le (hq : q ≤ 1) : node q ≤ π/2 := by
  simpa only [node, Rat.cast_one, one_mul] using node_mono hq

theorem node_width (hpq : p ≤ q) : node q - node p ≤ 1.571 * ((q : ℝ) - p) := by
  have h : π/2 ≤ 1.571 := by linarith [pi_lt_d4]
  unfold node
  linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (Rat.cast_le.mpr hpq))]

theorem node_sin (hp : 0 < p) (ht : node p ≤ t) (ht' : t ≤ π/2) : (p : ℝ) ≤ sin t := by
  have hh := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2/π)
  rw [show 2 / π * node p = (p:ℝ) by unfold node; field_simp] at hh
  exact hh.trans (Real.mul_le_sin ((node_pos hp).le.trans ht) ht')

def patch (w z p q : ℚ) : Bool :=
  let l := ((pointH w p).scale z).hi
  let r := ((pointH w q).scale z).hi
  checks p && checks q &&
    decide (0 < p ∧ p ≤ q ∧ q ≤ 1 ∧ l ≤ 0.00001 ∧ r ≤ 0.00001 ∧
      (20 + 1/p^2)*(1.571*(q-p))^2/2 ≤ 0.00001 - l + (0.00001 - r))

/-- Each patch certifies an upper bound on a signed branch using only its two endpoint
values and the curvature bound. This also accommodates a small sign error near a zero. -/
theorem patch_sound {w z : ℚ} (hw : |(w:ℝ)| ≤ 1) (hz : (z:ℝ) = 1 ∨ (z:ℝ) = -1)
    (h : patch w z p q = true) :
    0 < p ∧ p ≤ q ∧ q ≤ 1 ∧
      ∀ x ∈ Icc (node p) (node q), (z:ℝ) * H w x ≤ 0.00001 := by
  simp only [patch, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp₀, hq₀⟩, hp, hpq, hq, hl, hr, hg⟩ := h
  have hp' : 0 < (p : ℝ) := Rat.cast_pos.mpr hp
  have hl' := ((point_bounds w p hp₀).1.scale z).2
  have hr' := ((point_bounds w q hq₀).1.scale z).2
  have ha := (Rat.cast_le (K := ℝ)).mpr hl
  have hb := (Rat.cast_le (K := ℝ)).mpr hr
  have hc := (Rat.cast_le (K := ℝ)).mpr hg
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_one, Rat.cast_ofNat, Rat.cast_ofScientific] at ha hb hc
  refine ⟨hp, hpq, hq, fun x hx => ?_⟩
  refine chord_upper (f := fun t => (z:ℝ) * H w t)
    (f' := fun t => (z:ℝ) * (P' t + 3*(w:ℝ)*cos (3*t)))
    (f'' := fun t => (z:ℝ) * (P'' t - 9*(w:ℝ)*sin (3*t)))
    (C := 20 + 1/(p:ℝ)^2) ?_ ?_ ?_ (hl'.trans ha) (hr'.trans hb) ?_ hx
  · exact fun t ht => (deriv_H _ ((node_pos hp).trans_le ht.1)
      (ht.2.trans (node_le hq))).const_mul _
  · exact fun t ht => (deriv_H' _ ((node_pos hp).trans_le ht.1)
      (ht.2.trans (node_le hq))).const_mul _
  · exact fun t ht => signed_lower ((node_pos hp).trans_le ht.1) (ht.2.trans (node_le hq))
      hw hz hp' (node_sin hp ht.1 (ht.2.trans (node_le hq)))
  · have hwd := pow_le_pow_left₀ (sub_nonneg.mpr (node_mono hpq)) (node_width hpq) 2
    linarith only [hl', hr', hc, mul_le_mul_of_nonneg_left hwd
      (by positivity : (0:ℝ) ≤ 20 + 1/(p:ℝ)^2)]

def patches (w z p q : ℚ) : List ℚ → Bool
  | [] => patch w z p q
  | c :: cs => patch w z p c && patches w z c q cs

theorem patches_sound {w z : ℚ} (hw : |(w:ℝ)| ≤ 1) (hz : (z:ℝ) = 1 ∨ (z:ℝ) = -1)
    {cs : List ℚ} (h : patches w z p q cs = true) :
    0 < p ∧ p ≤ q ∧ q ≤ 1 ∧
      ∀ x ∈ Icc (node p) (node q), (z:ℝ) * H w x ≤ 0.00001 := by
  induction cs generalizing p with
  | nil => exact patch_sound hw hz h
  | cons c cs ih =>
    simp only [patches, Bool.and_eq_true] at h
    obtain ⟨hp, hpc, _, ha⟩ := patch_sound hw hz h.1
    obtain ⟨_, hcq, hq, hb⟩ := ih h.2
    refine ⟨hp, hpc.trans hcq, hq, fun x hx => ?_⟩
    rcases le_total x (node c) with hxc | hcx
    · exact ha x ⟨hx.1, hxc⟩
    · exact hb x ⟨hcx, hx.2⟩

end Erdos1045.Box.Green.Support
