module

public import Diameter.Defs
public import Diameter.SecantJointPair
public import Diameter.SecantJointLinear
public import Diameter.SecantJointSector
public import Diameter.SecantJointBound
public import Diameter.FourierJoint
public import Diameter.IntervalTrials
import Diameter.BuildAfterMatrixRoot76

/-!
# Shared exclusion for the finite sign families

The geometry of a trial configuration enters through localization.
The only matrix input depends on the order, and the last comparison
is a quadratic form in the signs alone.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open Finset Real

variable {m : ℕ} [NeZero m] {s : Fin (2*m) → Bool} {z : Fin (2*m) → ℂ}

namespace Joint

theorem shift_flip (x : Fin m → ℂ) (i j : Fin (2*m)) :
    ratio (shift x) (i + Word.half m) (j + Word.half m) = -ratio (shift x) i j := by
  simp only [ratio, shift, halfIndex_opposite, grid_opposite]
  rw [show -grid i - -grid j = -(grid i - grid j) by ring, div_neg]

theorem flip (y : Fin (2*m) → ℂ) (i j : Fin (2*m)) :
    ratio y (i + Word.half m) (j + Word.half m) =
      ratio (diameter y) i j - ratio (center y) i j := by
  simp only [ratio, grid_opposite, diameter, center]
  rw [show -grid i - -grid j = -(grid i - grid j) by ring, div_neg]
  ring

theorem split (y : Fin (2*m) → ℂ) (i j : Fin (2*m)) :
    ratio y i j = ratio (diameter y) i j + ratio (center y) i j := by
  simp only [ratio, diameter, center]
  ring

theorem chord_eq (s : Fin (2*m) → Bool) (z : Fin (2*m) → ℂ)
    (i j : Fin (2*m)) (hij : j < i) :
    1 + ratio (shift (base s)) i j + ratio (z - reference s) i j = ratio z i j := by
  have h : grid i - grid j ≠ 0 := sub_ne_zero.mpr (grid_injective.ne hij.ne')
  simp only [ratio, shift, base, Pi.sub_apply, reference, lift]
  field_simp
  ring

theorem log_upper (hl : 11 ≤ m) (hu : m ≤ 16) (hi : Function.Injective z)
    (hs : ChordCaps grid z (Word.angles (2*m)) (Word.radii (2*m)))
    (s : Fin (2*m) → Bool) :
    let t := ticks m
    let y := z - reference s
    log (Δ z) - log (Δ (grid : Fin (2*m) → ℂ)) ≤
      pairs (coeff t.l) (coeff t.k) (coeff t.D) (scaled t.ae) (scaled t.ao) (base s) y +
      linear grid y := by
  let y := z - reference s
  let x := shift (base s)
  let t := ticks m
  have he (i j : Fin (2*m)) (hij : j < i) :
      2 * log ‖ratio z i j‖ ≤ pair (coeff t.l i j) (coeff t.k i j) (coeff t.D i j)
        (scaled t.ae) (scaled t.ao) (ratio x i j) (ratio y i j)
        (ratio (diameter y) i j) (ratio (center y) i j) + 2 * (ratio y i j).re +
        (extra (ratio x i j) (ratio y i j) -
          extra (ratio x (i + Word.half m) (j + Word.half m))
            (ratio y (i + Word.half m) (j + Word.half m))) / 2 := by
    obtain ⟨_,_,_,_,_,p,hd⟩ := scalar hl hu i j hij
    have hx := bound (by omega) (scalar_amp hl hu) s i j hij (scalar_sine hl hu i j hij)
    obtain ⟨hw,ha⟩ := hs i j hij
    have hn : ratio z i j ≠ 0 := div_ne_zero (sub_ne_zero.mpr (hi.ne hij.ne'))
      (sub_ne_zero.mpr (grid_injective.ne hij.ne'))
    have he := chord_eq s z i j hij
    change ‖ratio z i j‖ ≤ _ at hw
    change |(ratio z i j).arg| ≤ _ at ha
    rw [← he] at hw ha hn ⊢
    rw [flip y i j, show ratio x (i+Word.half m) (j+Word.half m) = -ratio x i j from
      shift_flip _ i j]
    exact pair_bound p hx hn hw ha (split y i j) (scalar_pos hl hu).1 (scalar_pos hl hu).2 hd
  rw [log_Δ_sub grid_injective hi]
  apply (sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ he i j (mem_Iio.mp hj)).trans_eq
  simp only [sum_add_distrib, balance, add_zero]
  rfl

theorem form_upper (hl : 11 ≤ m) (hu : m ≤ 16)
    (hz : Localized s grid mid z (GridAngle.table (2*m)).tau (GridAngle.table (2*m)).delta
      (Word.angles (2*m)) (Word.radii (2*m))) (hi : Function.Injective z) :
    let t := ticks m
    let y := z - reference s
    log (Δ z) - log (Δ (grid : Fin (2*m) → ℂ)) ≤
      form (GridAngle.table (2*m)).tau (GridAngle.table (2*m)).delta
        (scaled t.c) (scaled t.d) (scaled t.q) (scaled t.ae) (scaled t.ao)
        (coeff t.l) (coeff t.k) (coeff t.D) y (base s) (Secant.coeff (forced s)) (sign s) := by
  have hm : 1 < m := by omega
  have hs := sector_nonneg hm (scalar_sector hl hu).1 (scalar_sector hl hu).2
    (scaled (ticks m).q) hz
  have hp : transverse mid (epsilon m) (reference s) = freq (Secant.coeff (forced s)) :=
    funext (transverse_lift hm (forced s))
  dsimp only at hs
  rw [hp] at hs
  have hg := (hz.gauges.sub (gauges_lift (forced s))).penalty_zero (grid_frame m)
  change gauge (z - reference s) (tangent grid (z - reference s)) = 0 at hg
  have hc := linear_match hz.contacts
  have hh := log_upper hl hu hi hz.caps s
  dsimp only at hc hh
  rw [hc, neg_mul] at hh
  dsimp only [form]
  rw [hg, sub_zero, sub_eq_add_neg]
  exact hh.trans (add_le_add (le_add_of_nonneg_right hs) le_rfl)

theorem checked_upper (hl : 11 ≤ m) (hu : m ≤ 16) (h : Checked m)
    (hz : Localized s grid mid z (GridAngle.table (2*m)).tau (GridAngle.table (2*m)).delta
      (Word.angles (2*m)) (Word.radii (2*m))) (hi : Function.Injective z) :
    log (Δ z / ((2*m:ℕ):ℝ)^(2*m)) ≤
      ∑ i, ∑ j, mat m i j * sign s i * sign s j := by
  have hs := form_upper hl hu hz hi
  rw [grid_eq_regular, Δ_regular] at hs
  rw [Real.log_div (Δ_pos_iff.mpr hi).ne' (by positivity)]
  apply hs.trans
  apply h _ _ _ _ (sum_centered _)
  intro i
  have he := increment_lift (by omega : 1 < m) (forced s) i
  rw [increment, center_lift, center_lift, halfIndex_next, halfIndex_slot] at he
  exact he

end Joint

theorem joint_exclusion (hl : 11 ≤ m) (hu : m ≤ 16) (h : Joint.Checked m)
    (hz : Localized s grid mid z (GridAngle.table (2*m)).tau (GridAngle.table (2*m)).delta
      (Word.angles (2*m)) (Word.radii (2*m)))
    (hs : (∑ i, ∑ j, Joint.mat m i j * sign s i * sign s j) < (GridTrial.target (2*m) : ℝ)) :
    ¬ Optimal z := by
  intro ho
  have ht := GridTrial.log_lt (even_two_mul m) (by omega) (by omega)
  rw [← ho.2] at ht
  exact (ht.trans_le (Joint.checked_upper hl hu h hz ho.injective)).not_ge hs.le

end Erdos1045.Secant
