module

public import Diameter.Defs
public import Diameter.IntervalChordTurn
public import Diameter.SecantLift
public import Diameter.ConePolygon
public import Diameter.SecantPrices16
public import Diameter.Base
import Diameter.BuildAfterMatrixFrame22

@[expose] public section

noncomputable section

namespace Erdos1045.GridAngle

open Real Secant Cone Finset
open scoped ComplexConjugate Fin.NatCast

variable {m : ℕ} [NeZero m] {s : Fin (2*m) → Bool} {z : Fin (2*m) → ℂ}
  {a : Row}

theorem norm_diameter (hc : Contacts z (Word.endpoints s)) (i : Fin m) :
    ‖diameter z (slot i)‖ = 1 ∧ ‖diameter z (slot i+1)‖ = 1 := by
  have h := (grid_frame m).norm_matched hc i
  have h' := (grid_frame m).norm_matched hc (i+1)
  rw [matched, norm_mul, Complex.norm_conj, norm_grid, mul_one] at h
  rw [← (grid_frame m).match_next, norm_mul, Complex.norm_conj, norm_grid, mul_one] at h'
  exact ⟨h, h'⟩

theorem norm_transverseAxis (hc : Contacts z (Word.endpoints s)) (i : Fin m) :
    ‖transverseAxis s z (slot i)‖ = 1 := by
  have h := (grid_frame m).norm_crossed hc i
  change ‖transverseAxis s z (slot i) * conj (mid i)‖ = 1 at h
  rwa [norm_mul, Complex.norm_conj, norm_mid, mul_one] at h

theorem mid_factors (i : Fin m) :
    grid (slot i) * conj (mid i) =
      (cos (step m) : ℂ) - sin (step m) * Complex.I ∧
    conj (grid (slot i+1)) * mid i =
      (cos (step m) : ℂ) - sin (step m) * Complex.I := by
  have hp : (m : ℂ) * (epsilon m : ℂ) = (sin (step m) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, epsilon,
      mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne m : (m : ℝ) ≠ 0)]
  constructor
  · rw [(grid_frame m).left, hp, cosine]
  · have h := congrArg (starRingEnd ℂ) ((grid_frame m).right i)
    rw [hp, cosine, map_mul, starRingEnd_self_apply, map_add, Complex.conj_ofReal,
      map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← sub_eq_add_neg] at h
    exact h

theorem left_re (s : Fin (2*m) → Bool) (z : Fin (2*m) → ℂ) (i : Fin m) :
    (crossed s mid z i * conj (matched grid z i)).re =
      ((transverseAxis s z (slot i) * conj (diameter z (slot i))) *
        ((cos (step m) : ℂ) - sin (step m) * Complex.I)).re := by
  change (transverseAxis s z (slot i) * conj (mid i) * conj (matched grid z i)).re = _
  rw [matched, map_mul, starRingEnd_self_apply, ← (mid_factors i).1]
  congr 1
  ring

theorem right_re (s : Fin (2*m) → Bool) (z : Fin (2*m) → ℂ) (i : Fin m) :
    (crossed s mid z i * conj (matched grid z (i+1))).re =
      ((diameter z (slot i+1) * conj (transverseAxis s z (slot i))) *
        ((cos (step m) : ℂ) - sin (step m) * Complex.I)).re := by
  change (transverseAxis s z (slot i) * conj (mid i) * conj (matched grid z (i+1))).re = _
  rw [← Complex.conj_re, map_mul, starRingEnd_self_apply, map_mul, starRingEnd_self_apply,
    ← (grid_frame m).match_next, ← (mid_factors i).2]
  congr 1
  ring

theorem alignment_matches (z : Fin (2*m) → ℂ) :
    alignment z grid =
      2 * ((2*m : ℕ) : ℝ) * (∑ i : Fin m, (1 - (matched grid z i).re)) := by
  have he (i : Fin m) : (conj (grid (slot i)) * z (slot i)).re +
      (conj (grid (slot i + Word.half m)) * z (slot i + Word.half m)).re =
      2 * (matched grid z i).re := by
    rw [grid_opposite, map_neg, neg_mul, matched, diameter, div_mul_eq_mul_div]
    simp only [Complex.div_ofNat_re, Complex.mul_re, Complex.neg_re, Complex.sub_re,
      Complex.sub_im]
    ring
  rw [alignment, sum_slot (fun i ↦ (conj (grid i) * z i).re)]
  simp only [he, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem edges_of_entropy (hi : Function.Injective z)
    (hu : Perimeter.V z 1 1 ≤ (a.U : ℝ)) (i : Fin (2*m)) :
    0 < edgeRatio z i ∧ phi (edgeRatio z i) ≤ (a.U : ℝ) := by
  have hm := NeZero.pos m
  have hp (j : Fin (2*m)) : 0 < Perimeter.X z 1 1 j :=
    Perimeter.X_pos hi zero_lt_one (by decide) (by omega) j
  have he (j : Fin (2*m)) : edgeRatio z j = Perimeter.X z 1 1 j := by
    simp only [edgeRatio, Perimeter.X, Perimeter.angle, Nat.cast_one, mul_one, angle_eq]
  rw [he i]
  refine ⟨hp i, le_trans ?_ hu⟩
  exact single_le_sum (f := fun j ↦ Perimeter.phi (Perimeter.X z 1 1 j))
    (fun j _ ↦ Perimeter.phi_nonneg (hp j)) (mem_univ i)

theorem bound_rotations (h : a.Bounds (2*m)) (hm : 1 < m)
    (ho : BoundaryOrder z) (hi : Function.Injective z) (hc : Contacts z (Word.endpoints s))
    (hd : alignment z grid ≤ (a.D : ℝ)) (hu : Perimeter.V z 1 1 ≤ (a.U : ℝ)) :
    Rotations s grid mid z a.tau a.delta := by
  have he := edges_of_entropy hi hu
  refine ⟨by linarith only [h.tau], h.delta, by linarith only [h.sum, pi_gt_three], ?_, ?_, ?_⟩
  · intro i
    apply h.match (by omega)
    rw [alignment_matches] at hd
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hd
    exact single_le_sum (f := fun j ↦ 1 - (matched grid z j).re)
      (fun j _ ↦ sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq
        ((grid_frame m).norm_matched hc j))) (mem_univ i)
  · intro i
    rw [left_re]
    exact h.turn_cos (turns hm ho s (slot i)).1 (norm_diameter hc i).1
      (norm_transverseAxis hc i) he
  · intro i
    rw [right_re]
    exact h.turn_cos (turns hm ho s (slot i)).2 (norm_transverseAxis hc i)
      (norm_diameter hc i).2 he

theorem rotations (hl : 8 ≤ m) (hu : m ≤ 63)
    (ho : BoundaryOrder z) (hi : Function.Injective z) (hc : Word.Contacts s z)
    (hd : alignment z (regular (2*m)) ≤ ((table (2*m)).D : ℝ))
    (he : Perimeter.V z 1 1 ≤ ((table (2*m)).U : ℝ)) :
    Rotations s grid mid z (table (2*m)).tau (table (2*m)).delta := by
  rw [← grid_eq_regular] at hd
  exact bound_rotations (bounds (even_two_mul _) (by omega) (by omega)) (by omega) ho hi
    (contacts_of_word hc) hd he

theorem rotations16 {s : Fin (2*8) → Bool} {z : Fin (2*8) → ℂ}
    (ho : BoundaryOrder z) (hz : Optimal z) (hc : Word.Contacts s z)
    (hd : alignment z (regular 16) ≤ 0.1436) (he : Perimeter.V z 1 1 ≤ 0.0829) :
    Rotations s grid mid z Order16.tau Order16.delta := by
  have hD : ((table 16).D : ℝ) = 0.1436 := by norm_num [table, row]
  have hU : ((table 16).U : ℝ) = 0.0829 := by norm_num [table, row]
  have ht : (table 16).tau = Order16.tau := by decide +kernel
  have hv : (table 16).delta = Order16.delta := by decide +kernel
  rw [← ht, ← hv]
  exact rotations (m := 8) (by decide) (by decide) ho hz.injective hc
    (hd.trans_eq hD.symm) (he.trans_eq hU.symm)

end Erdos1045.GridAngle
