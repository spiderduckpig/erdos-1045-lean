module

public import Diameter.ProjectionConeScalar
public import Diameter.ProjectionConeG

/-!
# The cone quadratic estimate at all frequencies from three onward
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection

open Spectral

variable {n h : ℕ} [NeZero n]

theorem coneQuad_le (hn : 128 ≤ n) (hl : 3 ≤ h) (hu : h ≤ n/2)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z^2 ≤ x*y) :
    coneQuad n h x y z ≤ coneJ n h * y := by
  have hn' : (128:ℝ) ≤ n := by exact_mod_cast hn
  have hv : h + 2 ≤ n := by omega
  have hg := g_upper (show 2 ≤ h by omega) hv
  by_cases he : h = 3
  · subst h
    have hs : (n:ℝ) ≤ 2 * 0.259 * ((((3:ℕ):ℝ)-1)*(n-3-1)) := by
      push_cast
      linarith
    have hr := cone_g_small (by decide : 2 ≤ 3) hv
      (r := 0.065) (by push_cast; linarith only [hn'])
    refine (coneQuad_test (by decide) hv hx hy hz hs hr
      (by norm_num) (k := 1.455) (by norm_num) (by norm_num)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hy
    refine (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 1.455)).trans ?_
    rw [coneJ, min_eq_left (by omega : 3 ≤ n-3)]
    norm_num
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith
  have hl' : 4 ≤ h := by omega
  suffices hb : coneQuad n h x y z ≤ 1.34 * g n h * y by
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ hy)
    rw [coneJ_tail hl' (by omega), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hg (by norm_num)
  have hh : (4:ℝ) ≤ h := by exact_mod_cast hl'
  have hk : 64 ≤ (n:ℝ)-h := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 64+h ≤ n by omega)
  by_cases hm : 14 ≤ h
  · have hh' : (14:ℝ) ≤ h := by exact_mod_cast hm
    have hs : (n:ℝ) ≤ 2 * 0.05 * (((h:ℝ)-1)*(n-h-1)) := by
      linarith only [(large_mode_numeric hh' hk).2]
    exact coneQuad_test (by omega) hv hx hy hz hs (cone_g_large hn hm hu)
      (by norm_num) (by norm_num) (by norm_num)
  · have hh' : (h:ℝ) ≤ 13 := by exact_mod_cast (show h ≤ 13 by omega)
    have hs : (n:ℝ) ≤ 2 * 0.175 * (((h:ℝ)-1)*(n-h-1)) := by
      linarith only [hn',mul_nonneg (sub_nonneg.mpr hh) (show (0:ℝ) ≤ n-h-4 by linarith)]
    have hr := cone_g_small (by omega : 2 ≤ h) hv (r := 0.25)
      (by linarith only [hh',hn'])
    exact coneQuad_test (by omega) hv hx hy hz hs hr (by norm_num) (by norm_num) (by norm_num)

end Erdos1045.Projection
