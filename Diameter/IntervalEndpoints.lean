module

public import Diameter.Defs
public import Diameter.IntervalAngles
public import Diameter.IntervalLayers
public import Diameter.IntervalArc

@[expose] public section

namespace Erdos1045.GridAngle

open Real Cone

/-- The first edge angle uses the discrepancy between half an actual
turn and a full step of the regular reference. -/
def edgeMargin (n : ℕ) : ℚ := angleCap n 1 - (table n).tau

def EndCheck (n : ℕ) : Prop :=
  (table n).tau ≤ angleCap n (n/2) ∧
  (table n).delta ≤ (stepBox n).lo ∧
  0 ≤ edgeMargin n ∧ edgeMargin n ≤ (stepBox n).lo ∧
  ((stepBox n - QI.point (edgeMargin n)).sin 20).hi ≤
    ((sinStep n).scale ((table n).low/2)).lo

instance (n : ℕ) : Decidable (EndCheck n) := by unfold EndCheck; infer_instance

variable {n : ℕ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem endCheck (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) : EndCheck n := by
  obtain ⟨m,rfl⟩ := he
  have hlo : 8 ≤ m := by omega
  have hhi : m ≤ 63 := by omega
  interval_cases m <;> decide +kernel

theorem diameter_cap (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    ((table n).tau : ℝ) ≤ (angleCap n (n/2) : ℝ) :=
  Rat.cast_le.mpr (endCheck he hl hu).1

theorem edge_cap (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    {x : ℝ} (hx : 0 < x) (hU : phi x ≤ ((table n).U : ℝ)) :
    |arcsin (sin (π / n) * x / 2) - π / n| + ((table n).tau : ℝ) ≤
      (angleCap n 1 : ℝ) := by
  obtain ⟨_, hd, hb, hb', ht⟩ := endCheck he hl hu
  have h := bounds he hl hu
  have ha := step_holds n
  have hd' := (Rat.cast_le.mpr hd).trans ha.1
  have hm := (Rat.cast_le.mpr hb').trans ha.1
  have hn := (Rat.cast_nonneg (K := ℝ)).mpr hb
  have h₁ := ((ha.sub (QI.holds_point (edgeMargin n))).sin 20).le_of_hi_le_lo
    ((ha.sin 20).scale ((table n).low/2)) ht
  rw [Rat.cast_div, Rat.cast_ofNat] at h₁
  have hp : 0 ≤ sin (π / n) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith only [h.step, h.delta, pi_gt_three])
  have h₂ : sin (π / n - (edgeMargin n : ℝ)) ≤ sin (π / n)*x/2 := by
    linarith only [h₁, mul_le_mul_of_nonneg_right (h.ratios hx hU).1.le hp]
  have h₃ := arcsin_le_arcsin h₂
  rw [arcsin_sin (by linarith only [hm, pi_pos])
    (by linarith only [hn, h.step, h.delta, pi_gt_three])] at h₃
  have ht' := (abs_le.mp (h.turn hx hU)).2
  have h₄ : |arcsin (sin (π / n) * x / 2) - π / n| ≤ (edgeMargin n : ℝ) :=
    abs_le.mpr ⟨by linarith only [h₃], by linarith only [ht', hd', hn]⟩
  rw [edgeMargin, Rat.cast_sub] at h₄
  exact le_sub_iff_add_le.mp h₄

namespace At16

theorem angle_eq₁ {k : ℕ} (hl : 1 ≤ k) (hu : k ≤ 8) : B k = angleCap 16 k := by
  interval_cases k <;> decide +kernel

theorem cap_eq {k : ℕ} (hl : 1 ≤ k) (hu : k ≤ 8) : cap k = radiusCap 16 k := by
  interval_cases k <;> decide +kernel

theorem length {z : Fin 16 → ℂ} {k : ℕ} (hf : Feasible z) (hi : Function.Injective z)
    (hu : Perimeter.V z 1 1 ≤ ((table 16).U : ℝ))
    (hk : 1 ≤ k) (hk' : k ≤ 8) (i : Fin 16) :
    ‖ratio z k i‖ ≤ (radiusCap 16 k : ℝ) := by
  rw [← cap_eq hk hk']
  apply magnitude hf hi _ hk hk' i
  norm_num [table, row] at hu ⊢
  exact hu

end At16
end Erdos1045.GridAngle
