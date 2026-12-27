module

public import Diameter.StationaryAuto
public import Diameter.StationaryFast
import Diameter.BuildAfterSecantTicks44

/-! # Center checks allowing larger contact multipliers -/

@[expose] public section

noncomputable section

open Metric

namespace Erdos1045.Stationary.Grid

variable {n : ℕ} {e : Edges n} {r : Rows n} {Y : Input n} {W : Directions n}
  {w : Fin n → ℂ} {a b : Table} {x : State n}

/-- Contact multipliers occur only in terms evaluated exactly. -/
def bare (Y : Input n) : Input n
  | .inr (.inl _) => 0
  | i => Y i

def checkWide (Y : Input n) : Bool :=
  checkSize (bare Y) && onIdx (fun i => decide (|Y i| ≤ 1000*S))

theorem small_bare (h : checkWide Y = true) :
    Small (bare Y) ∧ ∀ j, Small (bare (step Y j)) := by
  rw [checkWide, Bool.and_eq_true] at h
  obtain ⟨hy,hs⟩ := small_of_check h.1
  refine ⟨hy, ?_⟩
  rintro j (i | (i | i))
  · exact hs j (.inl i)
  · norm_num [bare, S]
  · exact hs j (.inr (.inr i))

theorem wide_norm (h : checkWide Y = true) : ‖decode Y‖ ≤ 1000 := by
  rw [checkWide, Bool.and_eq_true] at h
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1000)).2 ?_
  intro i
  have hi : |Y i| ≤ 1000*S := of_decide_eq_true (onIdx_sound h.2 i)
  unfold S at hi
  have hr : |(Y i : ℝ)| ≤ 1000*10^48 := by exact_mod_cast hi
  rw [Real.norm_eq_abs, decode, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 10^48)]
  linarith

theorem wide_eval (e : Edges n) (hn : n ≤ 126) (hw : Nearby W w)
    (hy : Small (bare Y)) : Accurate e w (eval e W) Y := by
  rintro (⟨i,b⟩ | (k | k))
  · change |4 * 10^96 * coord (force e w (decode Y) i) b - (vertex e W Y i b : ℝ)| ≤ 10^54
    rw [force, vertex, Int.cast_sub, Int.cast_sub]
    have hsub (z t : ℂ) : coord (z-t) b = coord z b - coord t b := by cases b <;> rfl
    rw [hsub, hsub, mul_sub, mul_sub, contactForce_eq]
    obtain ⟨hl,hu⟩ := abs_le.mp (logForce_error Y i b)
    have hg : |4 * 10^96 * coord (gaugeForce w (gauges (decode Y)) i) b -
        ((4 * sumInt (fun k => G Y k * integerFrame W k i b) : ℤ) : ℝ)| ≤ 12 * 10^50 :=
      gaugeForce_error hw hy i b
    obtain ⟨gl,gu⟩ := abs_le.mp hg
    have hn' : (n : ℝ) ≤ 126 := by exact_mod_cast hn
    exact abs_le.mpr ⟨by linarith only [hl,gu,hn'], by linarith only [hu,gl,hn']⟩
  · change |4 * 10^96 * (1 - ‖chord (points (decode Y)) (e k)‖ ^ 2 / 4) -
      ((4 * S^2 - denom Y (e k).1 (e k).2 : ℤ) : ℝ)| ≤ _
    rw [chord, ← Complex.normSq_eq_norm_sq, denom_eq]
    simp only [S, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring_nf
    norm_num
  · refine (gaugeEq_error hw hy k).trans ?_
    have hn' : (n : ℝ) ≤ 126 := by exact_mod_cast hn
    linarith only [hn']

theorem wide_encloses (hn : n ≤ 126) (hsize : checkWide Y = true)
    (hsep : checkSeparation Y = true) (hw : Nearby W w)
    (hsamp : checkSamples (eval e W) Y b = true) :
    Encloses b (jac e w (decode Y)) := by
  obtain ⟨hy,hstep⟩ := small_bare hsize
  exact samples_enclose hn (separated_of_check hsep) (wide_eval e hn hw hy)
    (fun j => wide_eval e hn hw (hstep j)) hsamp

theorem generated_wide (hn : n ≤ 126) (hsize : checkWide Y = true)
    (hsep : checkSeparation Y = true) (hw : Nearby W (regular n))
    (hr : checkRows e r = true) (i j : ℕ) : |generated e r W Y i j| ≤ (2:ℤ)^90 :=
  generated_bound_of_encloses hn (separated_of_check hsep) (wide_norm hsize)
    (wide_encloses hn hsize hsep hw (generated_samples W Y hr)) i j

structure WideCertificate (e : Edges n) (Y : Input n) (W : Directions n) (a b : Table) : Prop where
  order : n ≤ 126
  size : checkWide Y = true
  separation : checkSeparation Y = true
  center : checkSharp (eval e W) Y = true
  samples : checkSamples (eval e W) Y b = true
  norm : checkNorm a (3*n+3) = true
  defect : checkDefect a b (3*n+3) = true

theorem WideCertificate.sharp (h : WideCertificate e Y W a b) (hw : Nearby W w) :
    ‖kkt e w (decode Y)‖ ≤ 1/10^42 :=
  sharp_bound (wide_eval e h.order hw (small_bare h.size).1) h.center

theorem WideCertificate.rootTest (h : WideCertificate e Y W a b) (hw : Nearby W w) :
    RootTest e w (decode Y) (inverse n a) :=
  Grid.rootTest h.order h.norm h.defect (wide_encloses h.order h.size h.separation hw h.samples)
    (separated_of_check h.separation) ((h.sharp hw).trans (by norm_num))

theorem WideCertificate.geometry (h : WideCertificate e Y W a b) (hw : Nearby W w)
    (hs : checkSlack e Y = true) (hc : x ∈ closedBall (decode Y) radius)
    (hx : kkt e w x = 0) :
    Feasible (points x) ∧ Function.Injective (points x) ∧
    ∀ i j, ‖points x i - points x j‖ = 2 ↔ Incident e i j := by
  obtain ⟨hf,he⟩ := feasible_of_slack hx hc (slack_of_check hs)
  exact ⟨hf, (h.rootTest hw).injective hc, he⟩

theorem WideCertificate.tight (h : WideCertificate e Y W a b) (hw : Nearby W w)
    (hm : x ∈ closedBall (decode Y) radius) (hx : kkt e w x = 0) :
    x ∈ closedBall (decode Y) tightRadius := by
  have ht := h.rootTest hw
  have hs : Separated (decode Y) (1/50 + 4 * tightRadius) := fun i j hij =>
    le_trans (by norm_num [tightRadius]) (ht.separated i j hij)
  have he := (ht.norm.apply (by norm_num) _).trans
    (mul_le_mul_of_nonneg_left (h.sharp hw) (by norm_num))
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

end Erdos1045.Stationary.Grid
