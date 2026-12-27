module

public import Diameter.FourierLayer
import Diameter.BuildAfterFiltersUsable

/-!
# The edge multiplier and quadratic form for the cone estimate
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection

open Spectral

def coneJ (n h : ℕ) : ℝ :=
  let d := min h (n-h)
  if d = 0 then 0 else if d = 1 then 0.345 else if d = 2 then 0.35 else
  if d = 3 then 0.37 else 1.34 * n / (((h:ℝ)+1)*((n:ℝ)-h+1))

def coneQuad (n h : ℕ) (x y z : ℝ) : ℝ :=
  let p := b n (h+1)
  let q := b n (n-h+1)
  let t := g n h
  let Y := (p+q-2*t)/4
  let W := Y + t - 2/(n:ℝ)
  let Z := (p-q)/4
  (1.145*Y-0.455*W)*x + 2*(1.145-0.455)*Z*z + (1.145*W-0.455*Y)*y

variable {n h : ℕ}

theorem coneJ_reflect (hh : h ≤ n) : coneJ n (n-h) = coneJ n h := by
  unfold coneJ
  rw [Nat.sub_sub_self hh, min_comm, Nat.cast_sub hh, sub_sub_cancel, mul_comm ((n:ℝ)-h+1)]

theorem coneJ_tail (hl : 4 ≤ h) (hu : h+4 ≤ n) :
    coneJ n h = 1.34 * n / (((h:ℝ)+1)*((n:ℝ)-h+1)) := by
  unfold coneJ
  simp only [ite_eq_right (show min h (n-h) ≠ 0 by omega),
    ite_eq_right (show min h (n-h) ≠ 1 by omega),
    ite_eq_right (show min h (n-h) ≠ 2 by omega),
    ite_eq_right (show min h (n-h) ≠ 3 by omega)]

theorem coneJ_bounds (hn : 128 ≤ n) : 0 ≤ coneJ n h ∧ coneJ n h ≤ 0.37 := by
  by_cases hs : 4 ≤ h ∧ h+4 ≤ n
  · rw [coneJ_tail hs.1 hs.2]
    have hw : (4:ℝ) ≤ h := by exact_mod_cast hs.1
    have hv : (h:ℝ)+4 ≤ n := by exact_mod_cast hs.2
    have hp : 0 < (n:ℝ)-h+1 := by linarith
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    have hn' : (128:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hv),hn']
  simp only [coneJ]
  split_ifs <;> first | norm_num; done | omega

end Erdos1045.Projection
