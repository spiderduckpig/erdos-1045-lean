module

public import Diameter.StationaryCertificate
import Diameter.BuildAfterSaturationSlice

/-! # A sharper enclosure from the center residual -/

@[expose] public section

noncomputable section

open Complex Metric Matrix

namespace Erdos1045.Stationary.Grid

variable {n : ℕ} {Y : Input n} {x : State n} {W : Directions n} {w : Fin n → ℂ}
  {e : Edges n} {a b : Table} {F : Input n → Input n}

def tightRadius : ℝ := 1/10^31

def checkSharp (F : Input n → Input n) (Y : Input n) : Bool :=
  onIdx fun i => decide (|F Y i| ≤ 10^54)

theorem sharp_bound (ha : Accurate e w F Y) (hc : checkSharp F Y = true) :
    ‖kkt e w (decode Y)‖ ≤ 1/10^42 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/10^42)).2 ?_
  intro i
  have h₁ : |F Y i| ≤ 10^54 := of_decide_eq_true (onIdx_sound hc i)
  have h₂ : |(F Y i : ℝ)| ≤ 10^54 := by exact_mod_cast h₁
  rw [Real.norm_eq_abs]
  obtain ⟨hl,hu⟩ := abs_le.mp (ha i)
  obtain ⟨hl',hu'⟩ := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith only [hl,hl'], by linarith only [hu,hu']⟩

theorem Certificate.tight (h : Certificate e Y W a b) (hw : Nearby W w)
    (hc : checkSharp (eval e W) Y = true) (hm : x ∈ closedBall (decode Y) radius)
    (hx : kkt e w x = 0) : x ∈ closedBall (decode Y) tightRadius := by
  have ht := h.rootTest hw
  have hr := sharp_bound (accurate_eval e h.order hw (small_of_check h.size).1) hc
  have hs : Separated (decode Y) (1/50 + 4 * tightRadius) := fun i j hij =>
    le_trans (by norm_num [tightRadius]) (ht.separated i j hij)
  have he := (ht.norm.apply (by norm_num) _).trans
    (mul_le_mul_of_nonneg_left hr (by norm_num))
  have hn : 0 ≤ tightRadius := by norm_num [tightRadius]
  have ha := existsUnique_zero hn (by norm_num : (0:ℝ) ≤ 10^10)
    (by norm_num [tightRadius] : 0 ≤ 1100000000 * tightRadius) (by norm_num : (0:ℝ) ≤ 1/10)
    (by norm_num [tightRadius]) ht.norm ht.defect (he.trans (by norm_num [tightRadius]))
    (Remainder.kkt e w ht.order hn hs)
  obtain ⟨y, hy, h₀⟩ := ha.exists
  have hmem : y ∈ closedBall (decode Y) radius :=
    closedBall_subset_closedBall (by norm_num [tightRadius, radius] : tightRadius ≤ radius) hy
  rw [ht.existsUnique.unique ⟨hm,hx⟩ ⟨hmem,h₀⟩]
  exact hy

theorem sq_tight (hx : x ∈ closedBall (decode Y) tightRadius)
    (hf : Feasible (points x)) (i j : Fin n) :
    |‖points x i - points x j‖^2 - (denom Y i j : ℝ) / 10^96| ≤ 1/10^29 := by
  have hh : |‖points x i - points x j‖ - ‖points (decode Y) i - points (decode Y) j‖| ≤
      4 * tightRadius :=
    (abs_norm_sub_norm_le _ _).trans (norm_chord_sub_le_of_mem hx (i,j))
  have hu : ‖points x i - points x j‖ + ‖points (decode Y) i - points (decode Y) j‖ ≤ 5 := by
    unfold tightRadius at hh
    linarith only [hf i j, (abs_le.mp hh).1]
  rw [← denom_eq, normSq_eq_norm_sq, sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (mul_le_mul hu hh (abs_nonneg _) (by norm_num)).trans (by norm_num [tightRadius])

end Erdos1045.Stationary.Grid
