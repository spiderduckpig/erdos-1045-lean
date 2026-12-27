module

public import Diameter.SmallSineLaws

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Set

def L (a b : ℝ) :=
  if b = a then (1 / sin a^2)/2 else B a b / (b-a)^2

def U (a b : ℝ) :=
  if b = a then pole a / 2 else (B a b - Φ (b/a)) / (b-a)^2

def V (a b : ℝ) :=
  if b = a then (1 / cos a^2)/2 else C a b / (b-a)^2

theorem csc_anti : AntitoneOn (fun x => 1/sin x^2) (Ioo 0 (π/2)) := by
  intro a ha b hb hab
  have hs := sin_pos_of_mem_Ioo (half_pi_mem ha)
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hs.le (Perimeter.sin_mono ha.1.le hb.2.le hab) 2)

theorem sec_mono : MonotoneOn (fun x => 1/cos x^2) (Ioo 0 (π/2)) := by
  intro a ha b hb hab
  have hc := cos_pos hb
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hc.le (Perimeter.cos_anti ha.1.le hb.2.le hab) 2)

theorem B_lower {a z b : ℝ} (ha : a ∈ Ioo 0 (π/2)) (hz : z ∈ Ioo 0 (π/2))
    (hb : b ∈ Ioo 0 (π/2)) (hzb : z ≤ b) :
    L a b * (z-a)^2 ≤ B a z := by
  have F : Law (Ioo 0 (π/2)) (fun x => -log (sin x))
      (fun x => -(cos x / sin x)) (fun x => 1/sin x^2) :=
    ⟨convex_Ioo _ _,fun x hx => logSinLaw.first x (half_pi_mem hx),
      fun x hx => logSinLaw.second x (half_pi_mem hx)⟩
  rw [← rem_sin (half_pi_mem ha) (half_pi_mem hz)]
  unfold L
  split_ifs with h
  · subst b
    apply F.lower ha hz
    intro t ht
    have h₁ := csc_anti (F.chord_mem ha hz ht) ha (by nlinarith [ht.1])
    linarith
  · rw [← rem_sin (half_pi_mem ha) (half_pi_mem hb)]
    exact F.decreasing ha hz hb hzb h csc_anti

theorem C_upper {a z b : ℝ} (ha : a ∈ Ioo 0 (π/2)) (hz : z ∈ Ioo 0 (π/2))
    (hb : b ∈ Ioo 0 (π/2)) (hzb : z ≤ b) :
    C a z ≤ V a b * (z-a)^2 := by
  rw [← rem_cos ha hz]
  unfold V
  split_ifs with h
  · subst b
    apply logCosLaw.upper ha hz
    intro t ht
    have h₁ := sec_mono (logCosLaw.chord_mem ha hz ht) ha (by nlinarith [ht.1])
    linarith
  · rw [← rem_cos ha hb]
    exact logCosLaw.increasing ha hz hb hzb h sec_mono

theorem B_upper {a z b : ℝ} (ha : a ∈ Ioo 0 π) (hz : z ∈ Ioo 0 π)
    (hb : b ∈ Ioo 0 π) (hzb : z ≤ b) :
    B a z ≤ Φ (z/a) + U a b * (z-a)^2 := by
  have F := logSinLaw.sub logLaw
  rw [add_comm,← sub_le_iff_le_add,← rem_sin ha hz,← rem_log ha hz,← rem_sub]
  unfold U
  split_ifs with h
  · subst b
    apply F.upper ha hz
    intro t ht
    have h₁ := pole_mono (F.chord_mem ha hz ht) ha (by nlinarith [ht.1])
    change pole _ ≤ _
    linarith
  · rw [← rem_sin ha hb,← rem_log ha hb,← rem_sub]
    exact F.increasing ha hz hb hzb h pole_mono

theorem B_rebate {a z : ℝ} (ha : a ∈ Ioo 0 π) (hz : z ∈ Ioo 0 π) :
    Φ (z/a) + (z-a)^2/6 ≤ B a z := by
  have F := logSinLaw.sub logLaw
  have hr := F.lower ha hz (1/6) fun t ht => by
    change _ ≤ pole _
    linarith [pole_lower (F.chord_mem ha hz ht)]
  rw [rem_sub,rem_sin ha hz,rem_log ha hz] at hr
  linarith

theorem B_two_poles {a z : ℝ} (ha : a ∈ Ioo 0 π) (hz : z ∈ Ioo 0 π) :
    B a z ≤ Φ (z/a) + Φ ((π-z)/(π-a)) + 117/1000 * (z-a)^2 := by
  have F := (logSinLaw.sub logLaw).sub logBackLaw
  have hr := F.upper ha hz (117/1000) fun t ht => by
    change pole _ - _ ≤ _
    linarith [pole_both (F.chord_mem ha hz ht)]
  rw [rem_sub,rem_sub,rem_sin ha hz,rem_log ha hz,rem_back ha hz] at hr
  linarith

end Erdos1045.Sine
