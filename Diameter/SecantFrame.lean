module

public import Diameter.Defs
public import Diameter.SecantRegion
public import Diameter.Word

/-!
# Half-period coordinates and gauges

A slot always uses the positively directed half of the matching diameter.
After advancing the final slot, both that diameter and its reference direction
change sign. Their relative coordinate therefore has period `m`.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open Finset Real
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m]

def slot (i : Fin m) : Fin (2 * m) := ⟨i.val, by omega⟩

def sign (s : Fin (2 * m) → Bool) (i : Fin m) : ℝ := if s (slot i) then 1 else -1

def diameter (x : Fin (2 * m) → ℂ) (j : Fin (2 * m)) : ℂ :=
  (x j - x (j + Word.half m)) / 2

def center (x : Fin (2 * m) → ℂ) (j : Fin (2 * m)) : ℂ :=
  (x j + x (j + Word.half m)) / 2

def matched (w x : Fin (2 * m) → ℂ) (i : Fin m) : ℂ :=
  diameter x (slot i) * conj (w (slot i))

def increment (u : Fin m → ℂ) (ε : ℝ) (x : Fin (2 * m) → ℂ) (i : Fin m) : ℂ :=
  (center x (slot i + 1) - center x (slot i)) * conj (u i) / (ε : ℂ)

def crossed (s : Fin (2 * m) → Bool) (u : Fin m → ℂ)
    (x : Fin (2 * m) → ℂ) (i : Fin m) : ℂ :=
  let e := Word.crossing s (slot i)
  ((x e.1 - x e.2) / 2) * conj (u i)

def radial (w x : Fin (2 * m) → ℂ) (i : Fin m) : ℝ := -(matched w x i).re

def tangent (w x : Fin (2 * m) → ℂ) (i : Fin m) : ℝ := (matched w x i).im

def normal (u : Fin m → ℂ) (ε : ℝ) (x : Fin (2 * m) → ℂ) (i : Fin m) : ℝ :=
  (increment u ε x i).re

def transverse (u : Fin m → ℂ) (ε : ℝ) (x : Fin (2 * m) → ℂ) (i : Fin m) : ℝ :=
  (increment u ε x i).im

variable {w z z₀ x : Fin (2 * m) → ℂ} {u : Fin m → ℂ} {ε C : ℝ}
  {s : Fin (2 * m) → Bool}

omit [NeZero m] in
@[simp] theorem slot_val (i : Fin m) : (slot i).val = i.val := rfl

omit [NeZero m] in
theorem slot_injective : Function.Injective (slot (m := m)) :=
  fun _ _ h ↦ Fin.ext (congrArg (fun i : Fin (2 * m) ↦ i.val) h)

omit [NeZero m] in
theorem sign_sq (s : Fin (2 * m) → Bool) (i : Fin m) : sign s i ^ 2 = 1 := by
  unfold sign
  split <;> norm_num

theorem slot_next (i : Fin m) :
    slot i + 1 = slot (i + 1) ∨ slot i + 1 = slot (i + 1) + Word.half m := by
  have hm := NeZero.pos m
  have he : (slot i + 1).val = i.val + 1 :=
    Fin.val_add_one_of_lt' (by rw [slot_val]; omega)
  by_cases hi : i.val + 1 < m
  · left
    apply Fin.ext
    rw [he, slot_val, Fin.val_add_one_of_lt' hi]
  · right
    have hv : (i + 1).val = 0 := by
      rw [Fin.val_add_eq_ite, Fin.val_one']
      by_cases hm' : m = 1
      · rw [show 1 % m = 0 by rw [hm']]
        split <;> omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 < m)]
        split <;> omega
    apply Fin.ext
    rw [he, Word.val_add_half, slot_val, hv, ite_eq_left hm]
    omega

theorem sum_slot (f : Fin (2 * m) → ℝ) :
    ∑ i, f i = ∑ j : Fin m, (f (slot j) + f (slot j + Word.half m)) := by
  have h₁ : (∑ j : Fin m, f (slot j)) =
      ∑ i : Fin (2 * m) with i.val < m, f i := by
    refine sum_bij (fun j _ ↦ slot j) (fun j _ ↦ ?_) (fun _ _ _ _ h ↦ slot_injective h)
      (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · exact mem_filter.mpr ⟨mem_univ _, j.isLt⟩
    · exact ⟨⟨i.val, (mem_filter.mp hi).2⟩, mem_univ _, Fin.ext rfl⟩
  have h₂ : (∑ j : Fin m, f (slot j + Word.half m)) =
      ∑ i : Fin (2 * m) with ¬i.val < m, f i := by
    refine sum_bij (fun j _ ↦ slot j + Word.half m) (fun j _ ↦ ?_)
      (fun _ _ _ _ h ↦ slot_injective (add_right_cancel h)) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [Word.val_add_half, slot_val, ite_eq_left j.isLt]
      omega
    · have h := (mem_filter.mp hi).2
      let j : Fin m := ⟨i.val - m, by omega⟩
      refine ⟨j, mem_univ _, Fin.ext ?_⟩
      rw [Word.val_add_half, slot_val, ite_eq_left j.isLt]
      change i.val - m + m = _
      omega
  rw [sum_add_distrib, h₁, h₂, sum_filter_add_sum_filter_not]

theorem diameter_half (x : Fin (2 * m) → ℂ) (j : Fin (2 * m)) :
    diameter x (j + Word.half m) = -diameter x j := by
  simp only [diameter, Word.add_half_twice]
  ring

theorem center_half (x : Fin (2 * m) → ℂ) (j : Fin (2 * m)) :
    center x (j + Word.half m) = center x j := by
  rw [center, center, Word.add_half_twice, add_comm (x _)]

theorem matched_sub (w z z₀ : Fin (2 * m) → ℂ) (i : Fin m) :
    matched w (z - z₀) i = matched w z i - matched w z₀ i := by
  simp only [matched, diameter, Pi.sub_apply]
  ring

theorem crossed_sub (s : Fin (2 * m) → Bool) (u : Fin m → ℂ)
    (z z₀ : Fin (2 * m) → ℂ) (i : Fin m) :
    crossed s u (z - z₀) i = crossed s u z i - crossed s u z₀ i := by
  simp only [crossed, Pi.sub_apply]
  ring

/-- Unit regular directions and their two midpoint identities. -/
structure Frame (w : Fin (2 * m) → ℂ) (u : Fin m → ℂ) (ε C : ℝ) : Prop where
  eps : 0 < ε
  cosine : 0 ≤ C
  unit : ∀ j, ‖w j‖ = 1
  mid : ∀ i, ‖u i‖ = 1
  opposite : ∀ j, w (j + Word.half m) = -w j
  left : ∀ i, w (slot i) * conj (u i) =
    (C : ℂ) - ((m : ℂ) * (ε : ℂ)) * Complex.I
  right : ∀ i, w (slot i + 1) * conj (u i) =
    (C : ℂ) + ((m : ℂ) * (ε : ℂ)) * Complex.I

theorem Frame.match_next (F : Frame w u ε C) (x : Fin (2 * m) → ℂ) (i : Fin m) :
    diameter x (slot i + 1) * conj (w (slot i + 1)) = matched w x (i + 1) := by
  rcases slot_next i with h | h
  · rw [h, matched]
  · rw [h, diameter_half, F.opposite, map_neg, neg_mul_neg, matched]

theorem Frame.resolve (F : Frame w u ε C) (a : ℂ) (j : Fin (2 * m)) :
    a * conj (w j) * w j = a := by
  rw [mul_assoc, Complex.conj_mul', F.unit]
  simp

/-- Rotation gauge in full-period and half-period coordinates. -/
theorem Frame.twice_sum (F : Frame w u ε C) (x : Fin (2 * m) → ℂ) :
    2 * ∑ j, tangent w x j = ∑ i, (x i * conj (w i)).im := by
  rw [sum_slot (fun i ↦ (x i * conj (w i)).im), Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [F.opposite, map_neg, tangent, matched, diameter, div_mul_eq_mul_div]
  simp only [mul_neg, Complex.neg_im, Complex.div_ofNat_im, sub_mul, Complex.sub_im]
  ring

structure Gauges (w z : Fin (2 * m) → ℂ) : Prop where
  translation : ∑ i, z i = 0
  rotation : ∑ i, (z i * conj (w i)).im = 0

omit [NeZero m] in
theorem Gauges.sub (hz : Gauges w z) (h₀ : Gauges w z₀) : Gauges w (z - z₀) := by
  constructor
  · simp only [Pi.sub_apply, sum_sub_distrib, hz.translation, h₀.translation, sub_self]
  · simp only [Pi.sub_apply, sub_mul, Complex.sub_im, sum_sub_distrib, hz.rotation,
      h₀.rotation, sub_self]

theorem Gauges.tangent_zero (G : Gauges w x) (F : Frame w u ε C) :
    ∑ j, tangent w x j = 0 := by
  linarith only [F.twice_sum x, G.rotation]

theorem Gauges.penalty_zero (G : Gauges w x) (F : Frame w u ε C) :
    gauge x (tangent w x) = 0 :=
  gauge_eq_zero G.translation (G.tangent_zero F)

/-- Exact decomposition of an intermediate chord into its two matching
directions and the center increment, with the prescribed crossing sign. -/
theorem crossed_eq (s : Fin (2 * m) → Bool) (u : Fin m → ℂ)
    (x : Fin (2 * m) → ℂ) (i : Fin m) :
    2 * crossed s u x i =
      (diameter x (slot i) + diameter x (slot i + 1) +
       (sign s i : ℂ) * (center x (slot i + 1) - center x (slot i))) * conj (u i) := by
  have h : slot i + 1 + Word.half m = slot i + Word.half m + 1 := add_right_comm _ _ _
  cases hs : s (slot i) <;>
    simp only [crossed, Word.crossing, hs, Bool.false_eq_true, ite_false, ite_true, sign,
      center, diameter, h, Complex.ofReal_neg, Complex.ofReal_one] <;> ring

/-- Difference of the matching directions expressed in the midpoint frame. -/
theorem Frame.crossed_eq (F : Frame w u ε C) (s : Fin (2 * m) → Bool)
    (x : Fin (2 * m) → ℂ) (i : Fin m) :
    2 * crossed s u x i =
      matched w x i * ((C : ℂ) - ((m : ℂ) * ε) * Complex.I) +
      matched w x (i + 1) * ((C : ℂ) + ((m : ℂ) * ε) * Complex.I) +
      (sign s i : ℂ) * ε * increment u ε x i := by
  have he : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr F.eps.ne'
  rw [Secant.crossed_eq, ← F.left i, ← F.right i, ← F.match_next]
  unfold matched increment
  rw [← mul_assoc _ (w (slot i)), ← mul_assoc _ (w (slot i + 1)), F.resolve, F.resolve]
  field_simp

end Erdos1045.Secant
