module

public import Diameter.ConvexSmallBounds
public import Diameter.ConvexDirection

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.SmallCaps

open Real Perimeter Finset
open scoped ComplexConjugate Fin.NatCast

variable {n k : ℕ} [NeZero n] {i : Fin n} {q : Fin n → ℂ}

/-- Discrete endpoints of both arcs, one half-step inside or outside the continuous cut. -/
structure Edges (i : Fin n) (k : ℕ) (q : Fin n → ℂ) : Prop extends ArcFrame i k q where
  inner : ∀ j ∈ arc i k,
    cos (angle n (k-1)) ≤ (q j).re ∧ |(q j).im| ≤ sin (angle n (k-1))
  outer : ∀ j ∉ arc i k, (q j).re ≤ cos (angle n (k+1))

theorem Edges.conjugate (h : Edges i k q) : Edges i k (fun j => conj (q j)) := by
  refine ⟨h.toArcFrame.reflect, ?_, ?_⟩
  · intro j hj
    simpa using h.inner j hj
  · intro j hj
    simpa using h.outer j hj

omit [NeZero n] in
private theorem phase_coords (i j : Fin n) (k : ℕ) :
    let t := angle n (j-i).val * 2 - angle n (k-1)
    (arcPhase i k j).re = cos t ∧ (arcPhase i k j).im = sin t := by
  dsimp only
  rw [arcPhase, regular_eq_exp, mul_comm Complex.I, Spectral.phase, ← Complex.exp_sub,
    show ((2 * π * ((j-i).val : ℝ) / n : ℝ) : ℂ) * Complex.I -
      ((π * ((k-1 : ℕ) : ℝ)/n : ℝ) : ℂ) * Complex.I =
      ((angle n (j-i).val * 2 - angle n (k-1) : ℝ) : ℂ) * Complex.I by
        unfold angle; push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl,rfl⟩

private theorem arc_mem (i j : Fin n) (hk : k ≤ n) : j ∈ arc i k ↔ (j-i).val < k := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    have ht' := mem_range.mp ht
    rwa [add_sub_cancel_left, Fin.val_cast_of_lt (ht'.trans_le hk)]
  · intro h
    exact mem_image.mpr ⟨(j-i).val,mem_range.mpr h,by simp⟩

theorem edges (i : Fin n) (hn : 16 ≤ n) (hk : k ∈ layers n) :
    Edges i k (arcPhase i k) := by
  obtain ⟨hk₀,hk₁⟩ := mem_layers.mp hk
  have hn' : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  refine ⟨arcPhase_frame i (by omega) hk, ?_, ?_⟩
  · intro j hj
    have ht := (arc_mem i j (by omega : k ≤ n)).mp hj
    have h₀ : ((j-i).val : ℝ) ≤ ((k-1 : ℕ) : ℝ) := by
      exact_mod_cast (show (j-i).val ≤ k-1 by omega)
    have h₁ : |angle n (j-i).val*2 - angle n (k-1)| ≤ angle n (k-1) := by
      rw [abs_le]
      unfold angle
      constructor <;> field_simp <;> linarith only [h₀,Nat.cast_nonneg (α := ℝ) (j-i).val]
    have h₂ := angle_le (by omega : k-1 ≤ n/2)
    obtain ⟨hr,hi⟩ := phase_coords i j k
    rw [hr,hi]
    constructor
    · apply le_trans (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith only [pi_pos,h₂]) h₁)
      rw [cos_abs]
    · rw [abs_le]
      obtain ⟨ha,hb⟩ := abs_le.mp h₁
      constructor
      · rw [← sin_neg]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith only [h₂])
          (hb.trans h₂) ha
      · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ha,h₂]) h₂ hb
  · intro j hj
    have ht : k ≤ (j-i).val := le_of_not_gt (mt (arc_mem i j (by omega : k ≤ n)).mpr hj)
    have h₀ : (k : ℝ) ≤ (j-i).val := by exact_mod_cast ht
    have h₁ : ((j-i).val : ℝ)+1 ≤ n := by exact_mod_cast (j-i).isLt
    let t := angle n (j-i).val*2 - angle n (k-1)
    have ha : angle n (k+1) ≤ t := by
      unfold t angle
      rw [Nat.cast_sub hk₀]
      push_cast
      field_simp
      linarith only [h₀]
    have hb : angle n (k+1) ≤ 2*π-t := by
      unfold t angle
      rw [Nat.cast_sub hk₀]
      push_cast
      field_simp
      linarith only [h₁]
    have hp := angle_pos (n := n) (by omega : 0 < k+1)
    rw [(phase_coords i j k).1]
    change cos t ≤ _
    rcases le_total t π with h|h
    · exact cos_le_cos_of_nonneg_of_le_pi hp.le h ha
    · rw [← cos_two_pi_sub t]
      exact cos_le_cos_of_nonneg_of_le_pi hp.le (by linarith only [h]) hb

end Erdos1045.Cone.SmallCaps

