module

public import Diameter.ConvexOptimal
public import Diameter.GraphWeights
public import Diameter.SaturationHinges
public import Diameter.SaturationMotions
public import Diameter.SaturationWeights
public import Mathlib.Tactic.LinearCombination
import Diameter.BuildAfterGraphRelabel

/-! # Contact degrees and equilibrium on a circle -/

@[expose] public section

namespace Erdos1045

open Finset Saturation

variable {n : ℕ} {z : Fin n → ℂ} {μ : Fin n → Fin n → ℝ}

/-- An affine expression for the squared radii gives, at each site, a
vector with unit real projection against every reciprocal difference. -/
theorem Saturation.Plane.radial (hp : Plane z (radii z)) (i : Fin n) :
    ∃ D : ℂ, ∀ j, D.re * ((z i).re - (z j).re) + D.im * ((z i).im - (z j).im) =
      Complex.normSq (z i - z j) := by
  obtain ⟨a,b,c,h⟩ := hp
  refine ⟨⟨2*(z i).re-b,2*(z i).im-c⟩,fun j => ?_⟩
  have hi := h i
  have hj := h j
  simp only [radii, Complex.sq_norm, Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hi hj ⊢
  linarith only [hi,hj]

theorem Equilibrium.row_of_plane (h : Equilibrium z μ) (hi : Function.Injective z)
    (hp : Plane z (radii z)) (i : Fin n) :
    ∑ j, μ i j = (n : ℝ) - 1 := by
  obtain ⟨D,hD⟩ := hp.radial i
  have hproj (j : Fin n) : (D / (z i - z j)).re = 1 - if j = i then 1 else 0 := by
    by_cases he : j = i
    · simp [he]
    rw [ite_eq_right he, sub_zero, Complex.div_re, ← add_div, Complex.sub_re, Complex.sub_im,
      hD, div_self (Complex.normSq_pos.mpr (sub_ne_zero.mpr (hi.ne (Ne.symm he)))).ne']
  have hsum := h.project i D
  simp only [hproj,mul_sub,mul_one,mul_ite,mul_zero,sum_sub_distrib] at hsum
  simpa [h.diag] using hsum.symm

theorem Saturation.Plane.degree_le_two (hp : Plane z (radii z)) (ho : BoundaryOrder z)
    [DecidableRel (diameterGraph z).Adj] (i : Fin n) :
    (diameterGraph z).degree i ≤ 2 := by
  obtain ⟨D,hD⟩ := hp.radial i
  have hD' (j : Fin n) (hj : j ∈ (diameterGraph z).neighborFinset i) :
      D.re * ((z i).re - (z j).re) + D.im * ((z i).im - (z j).im) = 4 := by
    have hd : ‖z i - z j‖ = 2 := by simpa using hj
    rw [hD, ← Complex.sq_norm, hd]
    norm_num
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
  have hu : D.re * ((z b).re - (z a).re) + D.im * ((z b).im - (z a).im) = 0 := by
    linarith only [hD' a ha,hD' b hb]
  have hv : D.re * ((z c).re - (z a).re) + D.im * ((z c).im - (z a).im) = 0 := by
    linarith only [hD' a ha,hD' c hc]
  have hd := ho.orient_ne hab hbc hac
  have hre : D.re * orient (z a) (z b) (z c) = 0 := by
    simp only [orient, planeDet, Complex.sub_re, Complex.sub_im]
    linear_combination ((z c).im - (z a).im)*hu - ((z b).im - (z a).im)*hv
  have him : D.im * orient (z a) (z b) (z c) = 0 := by
    simp only [orient, planeDet, Complex.sub_re, Complex.sub_im]
    linear_combination ((z b).re - (z a).re)*hv - ((z c).re - (z a).re)*hu
  have hr := (mul_eq_zero.mp hre).resolve_right hd
  have ht := (mul_eq_zero.mp him).resolve_right hd
  have he := hD' a ha
  rw [hr,ht,zero_mul,zero_mul,zero_add] at he
  norm_num at he

theorem Equilibrium.full_of_plane (h : Equilibrium z μ) (hn : 3 ≤ n) (hf : Feasible z)
    (hi : Function.Injective z) (ho : BoundaryOrder z)
    (hc : (diameterGraph z).Connected)
    (hb : ∀ i j, (diameterGraph z).Adj i j → (diameterGraph z).IsBridge s(i,j) → 0 < μ i j)
    (hp : Plane z (radii z)) :
    (diameterEdges z).card = n ∧ ∀ i j, (diameterGraph z).Adj i j → 0 < μ i j := by
  classical
  exact (diameterGraph_thrackle hf hi ho).full_positive hc hn (hp.degree_le_two ho)
    h.symm h.nonneg h.support (h.row_of_plane hi hp) hb

end Erdos1045
