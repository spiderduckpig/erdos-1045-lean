module

public import Diameter.SmallSix
public import Diameter.WordTarget
public import Diameter.WordRephase
import Diameter.BuildAfterSmallSixEquality

/-!
# Equality in the six-site triangle bound

At a maximizing triangle with the three prescribed opposite contacts,
strictness in the radial estimate fixes the entire distance table.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Small.SixEquality

open Word
open scoped ComplexConjugate

private theorem radial_strict {p : ℝ} (hp : 0 ≤ p) (hpt : p < t) :
    p^2 * (1 - Real.sqrt 3 * p) < t^2 * (2*t) := by
  have ht := t_pos
  have ht4 : 1/4 < t := by nlinarith [t_rel, sq_pos_of_pos ht]
  have hs : 0 < 1 - Real.sqrt 3 * (t+p) := by
    linarith [root_three_t, mul_le_mul_of_nonneg_left hpt.le (Real.sqrt_nonneg 3)]
  rw [← root_three_t]
  have h : 0 < (t-p) * ((t+p) * (1 - Real.sqrt 3 * (t+p)) + Real.sqrt 3 * t * p) :=
    mul_pos (sub_pos.mpr hpt)
      (add_pos_of_pos_of_nonneg (mul_pos (by linarith) hs) (by positivity))
  linarith only [h]

private theorem cubic_eq {x y z k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hk : 0 < k) (hs : x+y+z ≤ 3*k) (he : k^3 ≤ x*y*z) :
    x = k ∧ y = k ∧ z = k := by
  have hp : 0 < z := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx hy) hn
    exact (pow_pos hk 3).not_ge (he.trans h)
  have h₁ : (x+y+z)^3 ≤ (3*k)^3 := pow_le_pow_left₀ (by positivity) hs 3
  have h₂ : (x+y-2*z)^2 * (4*(x+y)+z) + 27*z*(x-y)^2 ≤ 0 := by
    linarith only [he, h₁]
  have h₃ : x = y := by
    by_contra hn
    have ha : 0 ≤ (x+y-2*z)^2 * (4*(x+y)+z) := by positivity
    have hb := mul_pos (show 0 < 27*z by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    linarith only [h₂, ha, hb]
  have h₄ : x+y = 2*z := by
    by_contra hn
    have ha := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      (show 0 < 4*(x+y)+z by positivity)
    have hb : 0 ≤ 27*z*(x-y)^2 := by positivity
    linarith only [h₂, ha, hb]
  have h₅ : z = k := by
    have hz' : z ≤ k := by linarith
    apply hz'.eq_or_lt.resolve_right
    intro hl
    have hxz : x = z := by linarith
    have hyz : y = z := by linarith
    rw [hxz, hyz] at he
    have hlt := pow_lt_pow_left₀ hl hz (by decide : (3 : ℕ) ≠ 0)
    linarith only [hlt, he]
  exact ⟨by linarith, by linarith, h₅⟩

private theorem pair_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x+y ≤ 2*t) (hp : t^2 = x*y) : x = t ∧ y = t := by
  have he : x = y := by
    by_contra hn
    have h₁ := pow_le_pow_left₀ (show 0 ≤ x+y by positivity) hs 2
    have h₂ := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    linarith only [h₁,h₂,hp]
  subst y
  have h : x = t := (sq_eq_sq₀ hx t_pos.le).mp (by rw [hp, sq])
  exact ⟨h,h⟩

theorem triples_eq {p q r x y z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hp' : p ≤ t) (hq' : q ≤ t) (hr' : r ≤ t)
    (hs : x+y+z ≤ 3 - Real.sqrt 3*(p+q+r))
    (he : (p*q*r)^2 * (x*y*z) = 8*t^9) :
    p = t ∧ q = t ∧ r = t ∧ x = 2*t ∧ y = 2*t ∧ z = 2*t := by
  let m := (p+q+r)/3
  have hm : 0 ≤ m := by unfold m; positivity
  have hmt : m ≤ t := by unfold m; linarith
  have hxyz : (x+y+z)/3 ≤ 1 - Real.sqrt 3 * m := by unfold m; linarith
  have hnm : 0 ≤ 1 - Real.sqrt 3 * m := le_trans (by positivity) hxyz
  have hm' : m = t := by
    apply hmt.eq_or_lt.resolve_right
    intro hl
    apply he.symm.le.not_gt
    calc
      (p*q*r)^2 * (x*y*z) ≤ (m^3)^2 * (1 - Real.sqrt 3 * m)^3 := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) (amgm3 hp hq hr) 2)
          ((amgm3 hx hy hz).trans (pow_le_pow_left₀ (by positivity) hxyz 3))
          (by positivity) (by positivity)
      _ = (m^2 * (1 - Real.sqrt 3 * m))^3 := by ring
      _ < (t^2 * (2*t))^3 := pow_lt_pow_left₀ (radial_strict hm hl) (by positivity) (by decide)
      _ = 8*t^9 := by ring
  unfold m at hm'
  have hp₁ : p = t := by linarith only [hm',hq',hr',hp']
  have hq₁ : q = t := by linarith only [hm',hq',hr',hp']
  have hr₁ : r = t := by linarith only [hm',hq',hr',hp']
  refine ⟨hp₁,hq₁,hr₁,?_⟩
  rw [hp₁,hq₁,hr₁] at hs he
  have ht := t_pos
  apply cubic_eq hx hy hz (by positivity)
  · linarith only [hs,root_three_t]
  · apply le_of_mul_le_mul_left _ (show 0 < (t*t*t)^2 by positivity)
    rw [he]
    exact le_of_eq (by ring)

set_option maxHeartbeats 1800000 in
theorem distances {z : Sites} (hz : Optimal z)
    (h01 : d (z 0) (z 1) = 1) (h02 : d (z 0) (z 2) = 1) (h12 : d (z 1) (z 2) = 1)
    (h03 : d (z 0) (z 3) = 1) (h14 : d (z 1) (z 4) = 1) (h25 : d (z 2) (z 5) = 1) :
    SameDistances z six := by
  have h := two_triples (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)
  rw [h01,h02,h12] at h
  have hsum := radial_sum hz.1 h01 h02 h12
  have hb := radial_bound hz.1 h01 h02 h12
  have hu := triples_eq (radial_nonneg _ _ _ _) (radial_nonneg _ _ _ _)
    (radial_nonneg _ _ _ _) (d_nonneg (z 3) (z 4)) (d_nonneg (z 3) (z 5))
    (d_nonneg (z 4) (z 5)) (hb 3) (hb 4) (hb 5) (by linarith [hsum 3, hsum 4, hsum 5])
  obtain ⟨he, hf, hg, h34,h35,h45⟩ := hu (by
    have hv : Δ z = 2^33 * t^9 := hz.2.trans M_six
    rw [delta_six, h01, h02, h12] at hv
    rw [mul_pow, mul_pow, radial_sq, radial_sq, radial_sq]
    linear_combination (1/2^30) * hv)
  have hs3 := hsum 3
  have hs4 := hsum 4
  have hs5 := hsum 5
  rw [he,h03] at hs3
  rw [hf,h14] at hs4
  rw [hg,h25] at hs5
  have hp3 := radial_sq (z 0) (z 1) (z 2) (z 3)
  have hp4 := radial_sq (z 0) (z 1) (z 2) (z 4)
  have hp5 := radial_sq (z 0) (z 1) (z 2) (z 5)
  rw [he,h03,one_mul] at hp3
  rw [hf,h14,mul_one] at hp4
  rw [hg,h25,mul_one] at hp5
  obtain ⟨h13,h23⟩ := pair_eq (d_nonneg _ _) (d_nonneg _ _)
    (by linarith only [hs3, root_three_t]) hp3
  obtain ⟨h04,h24⟩ := pair_eq (d_nonneg _ _) (d_nonneg _ _)
    (by linarith only [hs4, root_three_t]) hp4
  obtain ⟨h05,h15⟩ := pair_eq (d_nonneg _ _) (d_nonneg _ _)
    (by linarith only [hs5, root_three_t]) hp5

  have hd (i j : Fin 6) (hij : i < j) : d (six i) (six j) = d (z i) (z j) := by
    rw [six_dist]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | norm_num [sixTable, h01,h02,h03,h04,h05,h12,h13,h14,h15,h23,h24,h25,h34,h35,h45]
  intro i j
  have hdist : d (six i) (six j) = d (z i) (z j) := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hd i j hlt
    · simp
    · rw [d_comm (six i), d_comm (z i), hd j i hgt]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold d at hdist
  linarith only [hdist]

end Erdos1045.Small.SixEquality

