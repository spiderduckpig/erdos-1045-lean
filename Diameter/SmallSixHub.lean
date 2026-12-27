module

public import Diameter.SmallSixCases

@[expose] public section

noncomputable section

namespace Erdos1045.Small

theorem orient_prod (a b c e : ℂ) :
    orient a b c * orient a c e =
      4 * ((d a b + d a c - d b c) * (d a c + d a e - d c e) -
        2 * d a c * (d a b + d a e - d b e)) := by
  simp only [orient, planeDet, Complex.sub_re, Complex.sub_im, d_coord]
  ring

theorem wing_ineq {x u y z : ℝ} (hg : gram 1 1 u x y z = 0)
    (hy : y ≤ 1) (hs : 0 ≤ (2-x)*(1+u-z) - 2*(1+u-y)) :
    x*u*(3+z-x-u) ≤ (1-z)^2 := by
  have hb : 0 ≤ (1-y)*((2-x)*(1+u-z) - 2*(1+u-y) + (1-y)) :=
    mul_nonneg (sub_nonneg.mpr hy) (add_nonneg hs (sub_nonneg.mpr hy))
  unfold gram at hg
  linarith only [hg,hb]

/-- The two short sides of a four-site arc bounded by two contacts from its center. -/
theorem wing {a b c e : ℂ} (hab : d a b = 1) (hac : d a c = 1) (hbe : d b e ≤ 1)
    (ho : 0 ≤ orient a b c * orient a c e) :
    d b c * d a e * (3 + d c e - d b c - d a e) ≤ (1 - d c e)^2 := by
  have hg := gram_zero a b c e
  rw [hab,hac] at hg
  rw [orient_prod,hab,hac] at ho
  exact wing_ineq hg hbe (by linarith)

theorem star_split {x u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ 1)
    (hv' : v ≤ 1) (hx' : x ≤ 1) (hg : gram 1 1 1 u x v = 0)
    (hs : 0 ≤ 2*(x-u-v)+u*v) :
    x = u+v + Real.sqrt (4-x) * Real.sqrt (u*v) := by
  have he : (x-u-v)^2 = (4-x)*(u*v) := by
    unfold gram at hg
    linear_combination -hg
  have hsign : 0 ≤ x-u-v := by
    by_contra hn
    have hh : 0 < u+v-x := by linarith
    have ha : u+v-x ≤ u := by nlinarith [mul_le_of_le_one_right hu hv']
    have hb : u+v-x ≤ v := by nlinarith [mul_le_of_le_one_left hv hu']
    have hp : 0 < u*v := lt_of_lt_of_le (sq_pos_of_pos hh)
      (by rw [sq]; exact mul_le_mul ha hb hh.le hu)
    nlinarith [mul_le_mul ha hb hh.le hu, mul_nonneg (sub_nonneg.mpr hx') hp.le]
  rw [← Real.sqrt_mul (by linarith : 0 ≤ 4-x), ← he, Real.sqrt_sq hsign]
  ring

/-- A point on a unit arc splits its chord with an exact mixed term. -/
theorem hub_arc {a b c e : ℂ} (hab : d a b = 1) (hac : d a c = 1) (hae : d a e = 1)
    (hbc : d b c ≤ 1) (hbe : d b e ≤ 1) (hce : d c e ≤ 1)
    (ho : 0 ≤ orient a b c * orient a c e) :
    d b e = len b c ^ 2 + len c e ^ 2 + Real.sqrt (4 - d b e) * (len b c * len c e) := by
  have hg := gram_zero a b c e
  rw [hab,hac,hae] at hg
  rw [orient_prod,hab,hac,hae] at ho
  have he := star_split (d_nonneg _ _) (d_nonneg _ _) hbc hce hbe hg (by linarith)
  rw [← len_sq b c, ← len_sq c e, ← mul_pow, Real.sqrt_sq
    (mul_nonneg (len_nonneg _ _) (len_nonneg _ _))] at he
  exact he

def Wing (x u v : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ 1 ≤ u+v ∧
  x*u^2*(3+v^2-x-u^2) ≤ (1-v^2)^2

theorem wing_of_order {a b c e : ℂ} (hab : d a b = 1) (hac : d a c = 1) (hbe : d b e ≤ 1)
    (hae : len a e ≤ 1) (hce : len c e ≤ 1)
    (ho : 0 ≤ orient a b c * orient a c e) :
    Wing (d b c) (len a e) (len c e) := by
  refine ⟨len_nonneg _ _,hae,len_nonneg _ _,hce,?_,?_⟩
  · have h1 : len a c = 1 := by unfold len; rw [(d_one_iff _ _).mp hac]; norm_num
    have h := len_triangle a e c
    rw [len_comm e c, h1] at h
    exact h
  · rw [len_sq,len_sq]
    exact wing hab hac hbe ho

theorem contact.d_eq {z : Sites} {i j : Fin 6} (h : contact z i j) :
    d (z i) (z j) = 1 := (d_one_iff _ _).mpr h

theorem hub_wings {z : Sites} (hf : Feasible z) (ho : BoundaryOrder z) (hh : Hub z) :
    Wing (d (z 2) (z 4)) (len (z 0) (z 5)) (len (z 4) (z 5)) ∧
    Wing (d (z 2) (z 4)) (len (z 0) (z 1)) (len (z 2) (z 1)) ∧
    d (z 2) (z 4) = len (z 2) (z 3)^2 + len (z 3) (z 4)^2 +
      Real.sqrt (4 - d (z 2) (z 4)) * (len (z 2) (z 3) * len (z 3) (z 4)) := by
  obtain ⟨h02,h03,h04⟩ := hh
  refine ⟨?_,?_,?_⟩
  · exact wing_of_order h02.d_eq h04.d_eq (d_le hf _ _) (len_le hf _ _) (len_le hf _ _)
      (mul_nonneg (ho (by decide) (by decide)).le (ho (by decide) (by decide)).le)
  · rw [d_comm]
    apply wing_of_order h04.d_eq h02.d_eq (d_le hf _ _) (len_le hf _ _) (len_le hf _ _)
    rw [orient_swap (z 0) (z 4), orient_swap (z 0) (z 2) (z 1), neg_mul_neg]
    exact mul_nonneg (ho (by decide) (by decide)).le (ho (by decide) (by decide)).le
  · exact hub_arc h02.d_eq h03.d_eq h04.d_eq (d_le hf _ _) (d_le hf _ _) (d_le hf _ _)
      (mul_nonneg (ho (by decide) (by decide)).le (ho (by decide) (by decide)).le)

end Erdos1045.Small
