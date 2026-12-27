module

public import Diameter.StationaryJacBound
public import Diameter.StationaryChunks
public import Diameter.StationaryPacked

/-! # Recover the integer Jacobian directly from the sampled increments -/

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Grid

variable {n : ℕ} {e : Edges n} {r : Rows n} {Y : Input n} {W : Directions n}

/-- The Jacobian table is determined by the grid center, without any additional data. -/
def generated (e : Edges n) (r : Rows n) (W : Directions n) (Y : Input n) (i j : ℕ) : ℤ :=
  evalChange e r W Y (fromNumber n j) (fromNumber n i) / (4 * 10^51)

theorem generated_samples (W : Directions n) (Y : Input n) (hr : checkRows e r = true) :
    checkSamples (eval e W) Y (generated e r W Y) = true := by
  apply checkSamples_of_quick hr
  apply onIdx_complete
  intro j
  apply onIdx_complete
  intro i
  apply decide_eq_true
  simp only [generated, fromNumber_number]
  let a := evalChange e r W Y j i
  let d : ℤ := 4 * 10^51
  have hd : 0 < d := by norm_num [d]
  change |a - d * (a / d)| ≤ (10:ℤ)^55
  rw [← Int.emod_def, abs_of_nonneg (Int.emod_nonneg _ hd.ne')]
  exact (Int.emod_lt_of_pos _ hd).le.trans (by norm_num [d])

theorem generated_encloses (hn : n ≤ 126) (hsize : checkSize Y = true)
    (hsep : checkSeparation Y = true) (hw : Nearby W (regular n))
    (hr : checkRows e r = true) :
    Encloses (generated e r W Y) (jac e (regular n) (decode Y)) := by
  obtain ⟨hy,hstep⟩ := small_of_check hsize
  exact samples_enclose hn (separated_of_check hsep) (accurate_eval e hn hw hy)
    (fun j => accurate_eval e hn hw (hstep j)) (generated_samples W Y hr)

theorem small_norm (hy : Small Y) : ‖decode Y‖ ≤ 1000 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1000)).2 ?_
  intro i
  have hi : |(Y i : ℝ)| ≤ 100 * 10^48 := by
    have h := hy i
    unfold S at h
    exact_mod_cast h
  rw [Real.norm_eq_abs, decode, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 10^48)]
  linarith

theorem generated_bound_of_encloses (hn : n ≤ 126)
    (hs : Separated (decode Y) (21/1000)) (hc : ‖decode Y‖ ≤ 1000)
    (he : Encloses (generated e r W Y) (jac e (regular n) (decode Y))) (i j : ℕ) :
    |generated e r W Y i j| ≤ (2:ℤ)^90 := by
  have h := he (fromNumber n i) (fromNumber n j)
  simp only [generated, fromNumber_number] at h
  change |10^19 * jac e (regular n) (decode Y) (fromNumber n i) (fromNumber n j) -
      (generated e r W Y i j : ℝ)| ≤ 10000 at h
  have h₁ := abs_le.mp h
  have h₂ := abs_le.mp (jac_size e hn hs hc (fromNumber n i) (fromNumber n j))
  have hu : |(generated e r W Y i j : ℝ)| ≤ 2^90 :=
    abs_le.mpr ⟨by linarith only [h₁.2,h₂.1], by linarith only [h₁.1,h₂.2]⟩
  exact_mod_cast hu

theorem generated_bound (hn : n ≤ 126) (hsize : checkSize Y = true)
    (hsep : checkSeparation Y = true) (hw : Nearby W (regular n))
    (hr : checkRows e r = true) (i j : ℕ) : |generated e r W Y i j| ≤ (2:ℤ)^90 :=
  generated_bound_of_encloses hn (separated_of_check hsep) (small_norm (small_of_check hsize).1)
    (generated_encloses hn hsize hsep hw hr) i j

end Erdos1045.Stationary.Grid
