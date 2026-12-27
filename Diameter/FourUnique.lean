module

public import Diameter.SmallFour
public import Diameter.WordGauge
import Diameter.BuildAfterFrozenWinning

/-!
# Equality in the four-point diameter bound

In the path case equality forces an additional diameter. In both cases the
resulting kite has the same complete distance table as the first four sites
of the six-point configuration. Its reflection exchanges labels one and two.
-/

@[expose] public section

noncomputable section

namespace Erdos1045
namespace Small.Kite

open scoped ComplexConjugate

theorem path_eq {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (hz' : z ≤ 1)
    (hg : gram 1 x z 1 y 1 = 0) (he : t^2 ≤ x*y*z) :
    (x = 1 ∧ y = t ∧ z = t) ∨ (x = t ∧ y = 1 ∧ z = t) := by
  have h := path_residual x y z
  rw [hg, neg_zero, zero_add] at h
  have hp : 3*(x*y)*z ≤ (1-x*y-z)^2 := by
    rw [← sub_nonneg, h]
    exact mul_nonneg (mul_nonneg (mul_nonneg hx hy) (sub_nonneg.mpr hx')) (sub_nonneg.mpr hy')
  obtain ⟨hxy, hzt, _⟩ := pair_rigid (mul_nonneg hx hy) hz
    ((mul_le_of_le_one_left hy hx').trans hy') hz' le_rfl hp he
  rw [hxy, hzt] at h
  have hr : t*(1-x)*(1-y) = 0 := by
    rw [← h]
    nlinarith only [t_rel]
  rcases mul_eq_zero.mp hr with h1 | h1
  · have h2 := (mul_eq_zero.mp h1).resolve_left t_pos.ne'
    have hx1 : x = 1 := by linarith only [h2]
    rw [hx1, one_mul] at hxy
    exact .inl ⟨hx1, hxy, hzt⟩
  · have hy1 : y = 1 := by linarith only [h1]
    rw [hy1, mul_one] at hxy
    exact .inr ⟨hxy, hy1, hzt⟩

theorem star_max_eq {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxz : x ≤ z) (hyz : y ≤ z) (hz' : z ≤ 1)
    (hg : gram 1 1 1 x y z = 0) (he : t^2 ≤ x*y*z) :
    x = t ∧ y = t ∧ z = 1 := by
  refine pair_rigid hx hy hxz hyz hz' ?_
    (he.trans (mul_le_of_le_one_right (mul_nonneg hx hy) hz'))
  rw [← sub_nonneg, star_residual, hg, neg_zero, zero_add]
  exact mul_nonneg (mul_nonneg hx hy) (sub_nonneg.mpr hz')

theorem star_eq {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (hz' : z ≤ 1)
    (hg : gram 1 1 1 x y z = 0) (he : t^2 ≤ x*y*z) :
    (x = t ∧ y = t ∧ z = 1) ∨ (y = t ∧ z = t ∧ x = 1) ∨ (z = t ∧ x = t ∧ y = 1) := by
  have hm : (x ≤ z ∧ y ≤ z) ∨ (y ≤ x ∧ z ≤ x) ∨ (z ≤ y ∧ x ≤ y) := by
    rcases le_total x y with hxy | hyx
    · rcases le_total y z with hyz | hzy
      · exact .inl ⟨hxy.trans hyz, hyz⟩
      · exact .inr (.inr ⟨hzy, hxy⟩)
    · rcases le_total x z with hxz | hzx
      · exact .inl ⟨hxz, hyx.trans hxz⟩
      · exact .inr (.inl ⟨hyx, hzx⟩)
  rcases hm with ⟨hxz,hyz⟩ | ⟨hyx,hzx⟩ | ⟨hzy,hxy⟩
  · exact .inl (star_max_eq hx hy hxz hyz hz' hg he)
  · refine .inr (.inl (star_max_eq hy hz hyx hzx hx' ?_ ?_))
    · rw [show gram 1 1 1 y z x = gram 1 1 1 x y z by unfold gram; ring, hg]
    · rwa [show y*z*x = x*y*z by ring]
  · refine .inr (.inr (star_max_eq hz hx hzy hxy hy' ?_ ?_))
    · rw [show gram 1 1 1 z x y = gram 1 1 1 x y z by unfold gram; ring, hg]
    · rwa [show z*x*y = x*y*z by ring]

private theorem table {z : Fin 4 → ℂ}
    (h01 : d (z 0) (z 1) = 1) (h02 : d (z 0) (z 2) = 1) (h03 : d (z 0) (z 3) = 1)
    (h12 : d (z 1) (z 2) = 1) (h13 : d (z 1) (z 3) = t) (h23 : d (z 2) (z 3) = t) :
    Word.SameDistances four z := by
  intro i j
  have he : d (z i) (z j) = d (four i) (four j) := by
    simp only [four, six_dist]
    fin_cases i <;> fin_cases j
    · exact d_self _
    · exact h01
    · exact h02
    · exact h03
    · exact (d_comm _ _).trans h01
    · exact d_self _
    · exact h12
    · exact h13
    · exact (d_comm _ _).trans h02
    · exact (d_comm _ _).trans h12
    · exact d_self _
    · exact h23
    · exact (d_comm _ _).trans h03
    · exact (d_comm _ _).trans h13
    · exact (d_comm _ _).trans h23
    · exact d_self _
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold d at he
  linarith only [he]

private theorem arrange {z : Fin 4 → ℂ} (a b c q : Fin 4)
    (hab : d (z a) (z b) = 1) (hac : d (z a) (z c) = 1) (haq : d (z a) (z q) = 1)
    (hbc : d (z b) (z c) = 1) (hbq : d (z b) (z q) = t) (hcq : d (z c) (z q) = t) :
    ∃ e : Equiv.Perm (Fin 4), Word.SameDistances four (z ∘ e) := by
  let f : Fin 4 → Fin 4 := ![a,b,c,q]
  have hd := table (z := z ∘ f) hab hac haq hbc hbq hcq
  have hi : Function.Injective f := by
    intro i j h
    exact (hd.optimal optimal_four).injective (congrArg z h)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).2 ⟨hi, rfl⟩), hd⟩

private theorem ordered {z : Fin 4 → ℂ} (hz : Optimal z) (h01 : d (z 0) (z 1) = 1)
    (ht : (d (z 0) (z 2) = 1 ∧ d (z 0) (z 3) = 1) ∨
          (d (z 1) (z 2) = 1 ∧ d (z 2) (z 3) = 1)) :
    ∃ e : Equiv.Perm (Fin 4), Word.SameDistances four (z ∘ e) := by
  have he : 4096*t^2 ≤ Δ z := four_lower.trans (le_of_eq hz.2.symm)
  rw [delta_four, h01] at he
  have hg := gram_zero (z 0) (z 1) (z 2) (z 3)
  rw [h01] at hg
  rcases ht with ⟨h02,h03⟩ | ⟨h12,h23⟩
  · rw [h02, h03] at hg he
    have hl : t^2 ≤ d (z 1) (z 2) * d (z 1) (z 3) * d (z 2) (z 3) := by
      nlinarith only [he]
    rcases star_eq (d_nonneg _ _) (d_nonneg _ _) (d_nonneg _ _)
        (d_le hz.1 1 2) (d_le hz.1 1 3) (d_le hz.1 2 3) hg hl with
        ⟨hx, hy, hw⟩ | ⟨hy, hw, hx⟩ | ⟨hw, hx, hy⟩
    · exact arrange (z := z) 0 2 3 1 h02 h03 h01 hw
        ((d_comm _ _).trans hx) ((d_comm _ _).trans hy)
    · exact arrange (z := z) 0 1 2 3 h01 h02 h03 hx hy hw
    · exact arrange (z := z) 0 1 3 2 h01 h03 h02 hy hx ((d_comm _ _).trans hw)
  · rw [h12, h23] at hg he
    have hl : t^2 ≤ d (z 0) (z 2) * d (z 1) (z 3) * d (z 0) (z 3) := by
      nlinarith only [he]
    rcases path_eq (d_nonneg _ _) (d_nonneg _ _) (d_nonneg _ _)
        (d_le hz.1 0 2) (d_le hz.1 1 3) (d_le hz.1 0 3) hg hl with
        ⟨hx, hy, hw⟩ | ⟨hx, hy, hw⟩
    · exact arrange (z := z) 2 0 1 3 ((d_comm _ _).trans hx) ((d_comm _ _).trans h12)
        h23 h01 hw hy
    · exact arrange (z := z) 1 2 3 0 h12 hy ((d_comm _ _).trans h01) h23
        ((d_comm _ _).trans hx) ((d_comm _ _).trans hw)

theorem distances {z : Fin 4 → ℂ} (hz : Optimal z) :
    ∃ e : Equiv.Perm (Fin 4), Word.SameDistances four (z ∘ e) := by
  obtain ⟨σ, h01, ht⟩ := tree_four hz
  obtain ⟨p, hp⟩ := ordered (hz.comp_perm σ) h01 ht
  exact ⟨p.trans σ, hp⟩

def flip : Equiv.Perm (Fin 4) where
  toFun := ![0,2,1,3]
  invFun := ![0,2,1,3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def turn : ℂ := ⟨1/2, -(Real.sqrt 3)/2⟩

theorem norm_turn : ‖turn‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold turn
  norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem mirror (i : Fin 4) : conj (four (flip i)) = turn * four i := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases i
  · change conj (0 : ℂ) = turn * 0
    simp
  · change conj (⟨1, Real.sqrt 3⟩ : ℂ) = turn * 2
    apply Complex.ext <;> norm_num [turn, Complex.mul_re, Complex.mul_im]
  · change conj (2 : ℂ) = turn * (⟨1, Real.sqrt 3⟩ : ℂ)
    apply Complex.ext <;> norm_num [turn, Complex.mul_re, Complex.mul_im] <;> nlinarith
  · change conj (⟨Real.sqrt 3, 1⟩ : ℂ) = turn * (⟨Real.sqrt 3, 1⟩ : ℂ)
    apply Complex.ext <;> norm_num [turn, Complex.mul_re, Complex.mul_im] <;> nlinarith

end Small.Kite

/-- The maximizing four-point configuration is unique up to rigid motions and labels. -/
theorem optimal_four_iff (z : Fin 4 → ℂ) :
    Optimal z ↔ ∃ e : Equiv.Perm (Fin 4), Word.Motion (z ∘ e) Small.four := by
  constructor
  · intro hz
    obtain ⟨e, he⟩ := Small.Kite.distances hz
    exact ⟨e, he.symm.motion ((hz.comp_perm e).injective.ne (show (1 : Fin 4) ≠ 0 by decide))⟩
  · rintro ⟨e, he⟩
    have hw := he.sameDistances.symm.optimal optimal_four
    simpa only [Function.comp_def, Equiv.apply_symm_apply] using hw.comp_perm e.symm

/-- A translation and a direct rotation suffice after permuting the four labels. -/
theorem optimal_four_direct_iff (z : Fin 4 → ℂ) :
    Optimal z ↔ ∃ (e : Equiv.Perm (Fin 4)) (a u : ℂ),
      ‖u‖ = 1 ∧ ∀ i, z (e i) = a + u * Small.four i := by
  constructor
  · intro hz
    obtain ⟨e, he⟩ := Small.Kite.distances hz
    obtain ⟨a, u, hu, hd | hd⟩ := he.motion
      (optimal_four.injective.ne (show (1 : Fin 4) ≠ 0 by decide))
    · exact ⟨e, a, u, hu, hd⟩
    · refine ⟨Small.Kite.flip.trans e, a, u * Small.Kite.turn,
        by rw [norm_mul, hu, Small.Kite.norm_turn, one_mul], fun i => ?_⟩
      change (z ∘ e) (Small.Kite.flip i) = _
      rw [hd, Small.Kite.mirror, mul_assoc]
  · rintro ⟨e, a, u, hu, hd⟩
    have he : Word.Motion Small.four (z ∘ e) := ⟨a, u, hu, .inl hd⟩
    have hw := he.sameDistances.optimal optimal_four
    simpa only [Function.comp_def, Equiv.apply_symm_apply] using hw.comp_perm e.symm

end Erdos1045

