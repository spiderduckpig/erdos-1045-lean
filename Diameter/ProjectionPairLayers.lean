module

public import Diameter.ConeCutLayers
public import Diameter.ProjectionCross

/-!
# Reindexing the force estimates by unoriented chord layers
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection

open Finset Perimeter
open scoped Fin.NatCast

variable {n k : ℕ} [NeZero n]

theorem pair_layers (F : Fin n → Fin n → ℝ)
    (hs : ∀ i j, F i j = F j i) (hd : ∀ i, F i i = 0) :
    ∑ i, ∑ j, F i j = 2 * ∑ k ∈ layers n, weight n k * ∑ i, F i (i + (k : Fin n)) := by
  refine Eq.trans ?_ (OddCase.sum_ordered_eq_layers F hs)
  refine sum_congr rfl fun i _ => ?_
  rw [sum_erase_eq_sub (mem_univ i),hd,sub_zero]

theorem layer_ne (hk : k ∈ layers n) (i : Fin n) : i + (k : Fin n) ≠ i := by
  intro h
  have h' := Cone.regular_gap_ne hk i
  rw [Cone.displacement,h,sub_self] at h'
  exact h' rfl

theorem ratio_layer (z : Fin n → ℂ) (hk : k ∈ layers n) (i : Fin n) :
    ratio z (regular n) i (i + (k : Fin n)) = Cone.ratio z k i := by
  rw [ratio_symm, ratio, ite_eq_right (layer_ne hk i)]
  rfl

theorem ratio_layers (z : Fin n → ℂ) (f : ℂ → ℝ) (hf : f 1 = 0) :
    ∑ i, ∑ j, f (ratio z (regular n) i j) =
      2 * ∑ k ∈ layers n, weight n k * ∑ i, f (Cone.ratio z k i) := by
  rw [pair_layers (fun i j => f (ratio z (regular n) i j))
    (fun i j => congrArg f (ratio_symm _ _ i j)) (fun i => by rw [ratio_diag,hf])]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  simp only [ratio_layer z hk]

theorem ratio_of_layers {z : Fin n → ℂ} {P : ℂ → Prop} (hd : P 1)
    (hp : ∀ k ∈ layers n, ∀ i, P (Cone.ratio z k i)) (i j : Fin n) :
    P (ratio z (regular n) i j) := by
  by_cases he : i = j
  · subst j
    rwa [ratio_diag]
  let l := (j-i).val
  have hl : l < n := (j-i).isLt
  have hcast : (l:Fin n) = j-i := Fin.cast_val_eq_self _
  have hl' : 0 < l := by
    by_contra! h
    have ht := Nat.eq_zero_of_le_zero h
    rw [ht,Nat.cast_zero] at hcast
    exact he (sub_eq_zero.mp hcast.symm).symm
  by_cases hk : l ≤ n/2
  · have hm : l ∈ layers n := mem_layers.mpr ⟨hl',hk⟩
    have h := hp l hm i
    rw [← ratio_layer z hm i,hcast,add_sub_cancel] at h
    exact h
  · have hm : n-l ∈ layers n := mem_layers.mpr ⟨by omega,by omega⟩
    have h := hp (n-l) hm j
    have heq : ((n-l:ℕ):Fin n) = -(l:Fin n) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add,Nat.sub_add_cancel hl.le,Fin.natCast_self]
    rw [← ratio_layer z hm j,heq,hcast,neg_sub,add_sub_cancel,ratio_symm] at h
    exact h

theorem radial_layers (z : Fin n → ℂ) :
    ∑ i, ∑ j, radial (ratio z (regular n) i j) = 2 * Cone.reciprocalSum z :=
  ratio_layers z radial (by simp [radial])

private theorem cot_angle {x : ℝ} (hx : 0 < x) (hx' : x ≤ Real.pi/2) :
    Real.cos x / Real.sin x ≤ 1 / x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  rw [div_le_div_iff₀ hs hx, one_mul]
  rcases hx'.eq_or_lt with h | h
  · rw [h,Real.cos_pi_div_two, zero_mul,Real.sin_pi_div_two]
    norm_num
  have ht := Real.le_tan hx.le h
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],h⟩)] at ht
  exact (mul_comm _ _).le.trans ht

theorem cot_layer (hk : k ∈ layers n) (i : Fin n) :
    |cot (regular n) i (i+(k:Fin n))| ≤ (n:ℝ) / Real.pi * (1/(k:ℝ)) := by
  obtain ⟨hk₀,hk₁⟩ := mem_layers.mp hk
  have hx := angle_pos (n := n) hk₀
  have hs := sin_angle_pos hk₀ hk₁
  have hc := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos],angle_le hk₁⟩
  have hf : ‖factor (regular n) i (i+(k:Fin n))‖ = 1 / Real.sin (angle n k) := by
    rw [factor,norm_div,norm_mul, norm_regular, norm_sub_rev, ← Cone.displacement,
      Cone.regular_gap hk, Complex.norm_ofNat]
    field_simp
  have hi := factor_re (regular_injective n) norm_regular (layer_ne hk i).symm
  refine le_trans ?_ ((cot_angle hx (angle_le hk₁)).trans_eq ?_)
  · apply le_of_sq_le_sq _ (div_nonneg hc hs.le)
    rw [sq_abs,cot,div_pow,le_div_iff₀ (pow_pos hs 2)]
    have hsq := congrArg (fun x : ℝ => x^2) hf
    rw [Complex.sq_norm,Complex.normSq_apply,hi,div_pow,eq_div_iff (pow_ne_zero 2 hs.ne')] at hsq
    linarith only [hsq,Real.sin_sq_add_cos_sq (angle n k)]
  · rw [angle,div_div_eq_mul_div]
    ring

def cotScale (n : ℕ) (i j : Fin n) : ℝ := Real.pi / n * |cot (regular n) i j|

omit [NeZero n] in
theorem cotScale_symm (i j : Fin n) : cotScale n i j = cotScale n j i := by
  rw [cotScale,cotScale,cot_antisymm,abs_neg]

theorem cotScale_eq (i j : Fin n) :
    |cot (regular n) i j| = (n:ℝ)/Real.pi * cotScale n i j := by
  have hn : (n:ℝ) ≠ 0 := NeZero.ne _
  unfold cotScale
  field_simp

theorem cotScale_layer (hk : k ∈ layers n) (i : Fin n) :
    cotScale n i (i+(k:Fin n)) ≤ 1/(k:ℝ) := by
  have ht := cot_layer hk i
  rw [cotScale_eq] at ht
  exact le_of_mul_le_mul_left ht (div_pos (Nat.cast_pos.mpr (NeZero.pos n)) Real.pi_pos)

end Erdos1045.Projection
