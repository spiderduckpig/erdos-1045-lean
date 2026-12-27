module

public import Diameter.ConeCap

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Finset Perimeter Spectral
open scoped ComplexConjugate Fin.CommRing

variable {n k d : ℕ} [NeZero n]

/-- Edge directions divided by the central direction of the arc. -/
def arcPhase (i : Fin n) (k : ℕ) (j : Fin n) : ℂ :=
  regular n (j-i) / phase n (k-1)

omit [NeZero n] in
theorem arcPhase_norm (i : Fin n) (k : ℕ) (j : Fin n) : ‖arcPhase i k j‖ = 1 := by
  rw [arcPhase, norm_div, norm_regular, norm_phase, div_one]

private theorem reg_cast (n : ℕ) [NeZero n] (k : ℕ) :
    regular n (k : Fin n) = w (k : ZMod n) := by
  rw [← w_finEquiv, map_natCast]

private theorem phase_pow (n h d : ℕ) : phase n h ^ d = phase n (d*h) := by
  induction d with
  | zero => simp [phase]
  | succ d ih => rw [pow_succ, ih, Nat.succ_mul, phase_add]

private theorem sum_phase_aux (i : Fin n) (k d : ℕ) {l : ℕ} (hl : l ≤ n) :
    ∑ j ∈ arc i l, arcPhase i k j ^ d =
      D l (d : ZMod n) / phase n (d*(k-1)) := by
  have hi : Set.InjOn (fun j : ℕ => i + (j : Fin n)) (↑(range l) : Set ℕ) := by
    intro j hj a ha h
    have hj' := (mem_range.mp hj).trans_le hl
    have ha' := (mem_range.mp ha).trans_le hl
    have he := congrArg Fin.val (add_left_cancel h : (j : Fin n) = a)
    rwa [Fin.val_cast_of_lt hj', Fin.val_cast_of_lt ha'] at he
  rw [arc, sum_image hi, D, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [arcPhase, add_sub_cancel_left, div_pow, phase_pow, reg_cast, ← w_mul_nat,
    mul_comm (j : ZMod n)]

theorem sum_arcPhase_pow (i : Fin n) (hk : 0 < k) (hkn : k ≤ n)
    (hd : 0 < d) (hdn : d < n) :
    ∑ j ∈ arc i k, arcPhase i k j ^ d =
      ((k * capW n k d : ℝ) : ℂ) := by
  rw [sum_phase_aux i k d hkn]
  have hD : D k (d : ZMod n) =
      ((sine n (d*k) / sine n d : ℝ) : ℂ) * phase n (d*(k-1)) := by
    simpa only [Nat.sub_add_cancel hk] using D_phase hd hdn (k-1)
  rw [hD, mul_div_cancel_right₀ _ (phase_ne_zero _ _)]
  have hk' : (k : ℝ) ≠ 0 := by positivity
  congr 1
  have h₁ : (d : ℝ)*angle n 1 = π*d/n := by unfold angle; push_cast; ring
  have h₂ : (d : ℝ)*angle n k = π*((d*k : ℕ) : ℝ)/n := by
    unfold angle
    push_cast
    ring
  rw [capW, h₁, h₂, ← mul_div_assoc, mul_div_mul_left _ _ hk']
  rfl

theorem sum_arcPhase_pow_all (i : Fin n) (k : ℕ) (hd : 0 < d) (hdn : d < n) :
    ∑ j, arcPhase i k j ^ d = 0 := by
  have hc : arc i n = univ := eq_univ_of_card _ (by rw [arc_card i le_rfl, Fintype.card_fin])
  rw [← hc, sum_phase_aux i k d le_rfl, D_eq_div _ (cast_ne_zero_of_pos_lt hd hdn),
    ZMod.natCast_self, mul_zero, w_zero, sub_self, zero_div, zero_div]

theorem arcPhase_eq (i j : Fin n) (hn : 2 ≤ n) (hk : k ∈ layers n) :
    (k * capW n k 1 : ℝ) * displacement (regular n) 1 j /
      displacement (regular n) k i = arcPhase i k j := by
  obtain ⟨hk₁, hk₂⟩ := mem_layers.mp hk
  have hu : (k : ℝ) * capW n k 1 = u n k := by
    rw [capW, one_mul, one_mul, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity : (k : ℝ) ≠ 0)]
    rfl
  have hD : D k (1 : ZMod n) = (u n k : ℂ) * phase n (k-1) := by
    simpa only [Nat.sub_add_cancel hk₁] using D_edge (by omega : 1 < n) (k-1)
  have hstep : displacement (regular n) k i =
      (u n k : ℂ) * phase n (k-1) * displacement (regular n) 1 i := by
    have h := D_mul k (1 : ZMod n)
    rw [hD, one_mul, ← reg_cast, ← Nat.cast_one (R := ZMod n), ← reg_cast] at h
    simp only [displacement, regular_add, ← mul_sub_one]
    rw [mul_left_comm, h]
  have hshift : displacement (regular n) 1 j =
      regular n (j-i) * displacement (regular n) 1 i := by
    simp only [displacement, mul_sub, ← regular_add, ← add_assoc, sub_add_cancel]
  have hbase := regular_gap_ne (mem_layers.mpr ⟨by omega, by omega⟩ : 1 ∈ layers n) i
  have hu' : (u n k : ℂ) ≠ 0 := by exact_mod_cast (u_pos hk₁ (by omega : k < n)).ne'
  have hp := phase_ne_zero n (k-1)
  rw [hu, hstep, hshift, arcPhase]
  field_simp

end Erdos1045.Cone

