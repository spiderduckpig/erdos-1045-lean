module

public import Diameter.WordLow
public import Diameter.WordLowData
public import Diameter.WordRegion

/-!
# Endpoint angles for the two short comparison lists
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word.Low

open Real Secant GridAngle
open scoped ComplexConjugate Fin.NatCast

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool} {z : Fin (2 * m) → ℂ}

def EdgeBound (n : ℕ) : Prop :=
  ∀ {x : ℝ}, 0 < x → Cone.phi x ≤ ((Low.row n).U : ℝ) →
    |arcsin (sin (π / n) * x / 2) - π / n| + ((Low.row n).tau : ℝ) ≤
      (Low.angle n 1 : ℝ)

theorem edge (hm : 1 < m) (ho : BoundaryOrder z) (hz : Optimal z) (hc : Contacts s z)
    (he : Perimeter.V z 1 1 ≤ ((Low.row (2 * m)).U : ℝ))
    (hcap : EdgeBound (2 * m))
    (hr : Rotations s grid mid z (Low.row (2 * m)).tau (Low.row (2 * m)).delta)
    (i : Fin (2 * m)) :
    |(Cone.ratio z 1 i).arg| ≤ (Low.angle (2 * m) 1 : ℝ) := by
  have hm' := rotated_bound hr hc
  obtain ⟨hp, hv⟩ := edges_of_entropy (a := Low.row (2 * m)) hz.injective he i
  have ha := hcap hp hv
  rw [angle_eq] at ha
  let r := sin (step m) * edgeRatio z i / 2
  have hrp : 0 < r := by unfold r; exact div_pos (mul_pos (step_sin_pos m) hp) zero_lt_two
  have heq : ‖z (i + 1) - z i‖ / 2 / 2 = r := by
    have hn := (step_sin_pos m).ne'
    unfold r edgeRatio
    field_simp
  have hD (j : Fin (2 * m)) : ‖diameter z j‖ = 1 := by
    rw [diameter, norm_div, hc.opposite]; norm_num
  have hE : ‖transverseAxis s z i‖ = 1 := by
    dsimp only [transverseAxis]
    rw [norm_div, hc.crossing]; norm_num
  obtain ⟨hL,hR⟩ := turns hm ho s i
  have hw := turn_diff (regular_step i)
  rw [Cone.ratio, Cone.chord, Cone.displacement, Cone.displacement, Nat.cast_one]
  cases hs : s i
  · have h : diameter z (i + 1) - transverseAxis s z i = (z (i + 1) - z i) / 2 := by
      simp only [diameter, transverseAxis, crossing, hs, Bool.false_eq_true, ite_false,
        show i + 1 + half m = i + half m + 1 by abel, ← sub_div, sub_sub_sub_cancel_right]
    have hh := (turn_of_chord hE (hD (i + 1)) hR.1 r
      (by rw [h, norm_div]; norm_num; exact heq)).2
    have he' : z (i + 1) - z i =
        2 * ((2 * r : ℝ) : ℂ) * Complex.I * diameter z (i + 1) * cis (-arcsin r) := by
      rw [h] at hh
      push_cast
      linear_combination 2 * hh
    rw [he', hw.2]
    refine (arg_of_turns (hD _) (norm_regular _) (mul_pos zero_lt_two hrp) (step_sin_pos m)).trans ?_
    rw [neg_sub_neg, abs_sub_comm]
    exact (add_le_add le_rfl (hm' _)).trans ha
  · have h : transverseAxis s z i - diameter z i = (z (i + 1) - z i) / 2 := by
      simp only [diameter, transverseAxis, crossing, hs, ite_true, ← sub_div,
        sub_sub_sub_cancel_right]
    have hh := (turn_of_chord (hD i) hE hL.1 r
      (by rw [h, norm_div]; norm_num; exact heq)).1
    have he' : z (i + 1) - z i =
        2 * ((2 * r : ℝ) : ℂ) * Complex.I * diameter z i * cis (arcsin r) := by
      rw [h] at hh
      push_cast
      linear_combination 2 * hh
    rw [he', hw.1]
    exact (arg_of_turns (hD _) (norm_regular _) (mul_pos zero_lt_two hrp) (step_sin_pos m)).trans
      ((add_le_add le_rfl (hm' _)).trans ha)

theorem half_cap (hn : 2 * m = 12 ∨ 2 * m = 14) :
    (Low.row (2 * m)).tau ≤ Low.angle (2 * m) m := by
  have ha : m = 6 ∨ m = 7 := by omega
  rcases ha with rfl | rfl <;> decide +kernel

theorem region_of_bounds {B U : PairArray (2 * m)}
    (hn : 2 * m = 12 ∨ 2 * m = 14)
    (hrotation : ∀ {s : Fin (2 * m) → Bool} {z : Fin (2 * m) → ℂ},
      BoundaryOrder z → Function.Injective z → Secant.Contacts z (endpoints s) →
      Cone.alignment z grid ≤ ((Low.row (2 * m)).D : ℝ) →
      Perimeter.V z 1 1 ≤ ((Low.row (2 * m)).U : ℝ) →
      Rotations s grid mid z (Low.row (2 * m)).tau (Low.row (2 * m)).delta)
    (hcap : EdgeBound (2 * m))
    (hbudgets : ∀ {z : Fin (2 * m) → ℂ}, BoundaryOrder z → Gauge z → Optimal z →
      Cone.alignment z (regular (2 * m)) ≤ ((Low.row (2 * m)).D : ℝ) ∧
      Perimeter.V z 1 1 ≤ ((Low.row (2 * m)).U : ℝ))
    (hlen : ∀ {z : Fin (2 * m) → ℂ}, Optimal z →
      Perimeter.V z 1 1 ≤ ((Low.row (2 * m)).U : ℝ) →
      ∀ {k : ℕ}, 1 ≤ k → k ≤ m → ∀ i, ‖Cone.ratio z k i‖ ≤ (Low.length (2 * m) k : ℝ))
    (hang : ∀ {z : Fin (2 * m) → ℂ}, BoundaryOrder z → Gauge z → Optimal z →
      ∀ {k : ℕ}, 2 ≤ k → k < m → ∀ i, |(Cone.ratio z k i).arg| ≤ (Low.angle (2 * m) k : ℝ))
    (hB : ∀ i j, j < i → B i j = (Low.angle (2 * m) (layer i j) : ℝ))
    (hU : ∀ i j, j < i → U i j = (Low.length (2 * m) (layer i j) : ℝ)) :
    Region m B U (Low.row (2 * m)).tau (Low.row (2 * m)).delta := by
  have hm : 1 < m := by omega
  have hrot (s z) (hz : Optimal z) (h : Realization (m := m) s z) :
      Rotations s grid mid z (Low.row (2 * m)).tau (Low.row (2 * m)).delta := by
    obtain ⟨hd, he⟩ := hbudgets h.order h.gauge hz
    rw [← grid_eq_regular] at hd
    exact hrotation h.order hz.injective (contacts_of_word h.contacts) hd he
  have ht : ((Low.row (2 * m)).tau : ℝ) < π / 2 := by
    rcases hn with ha | ha <;> rw [ha] <;> norm_num [Low.row] <;> linarith [Real.pi_gt_three]
  refine ⟨ht, ?_, hrot⟩
  intro s z hz h i j hij
  have he := (hbudgets h.order h.gauge hz).2
  have hr := hrot s z hz h
  obtain ⟨a,ha⟩ := chord_layer z hij
  rw [ha, hB i j hij, hU i j hij]
  obtain ⟨h₁,h₂⟩ := layer_bounds hij
  have h₂' : layer i j ≤ m := by omega
  refine ⟨hlen hz he h₁ h₂' a, ?_⟩
  rcases h₁.eq_or_lt with h₁ | h₁
  · rw [← h₁]
    exact edge hm h.order hz h.contacts he hcap hr a
  rcases h₂'.eq_or_lt with h₂' | h₂'
  · rw [h₂', half_ratio]
    exact (rotated_bound hr h.contacts a).trans (Rat.cast_le.mpr (half_cap hn))
  exact hang h.order h.gauge hz h₁ h₂' a

end Erdos1045.Word.Low
