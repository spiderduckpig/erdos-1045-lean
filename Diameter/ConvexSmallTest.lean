module

public import Diameter.ConvexSmallCentered

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.SmallCaps

open Real Perimeter Finset
open scoped Fin.NatCast ComplexConjugate

private theorem scale_bound {E h c L A V D ρ U M ℓ ℓ₀ : ℝ}
    (hc : 0 ≤ c) (hh : 0 ≤ h) (hL : 0 < L) (hℓ : ℓ ≤ ℓ₀) (hr : 1-D ≤ ρ)
    (ha : 0 ≤ A) (hv : 0 ≤ V)
    (ht : E/(2*L) + ℓ₀*max A 0*L + √(2*U*max V 0) + M*U + D*h*c < h*c) :
    1/(2*L)*E + ℓ*(A/(2*(1/(2*L)))) + √(2*U*V) + M*U < ((h-h)*ℓ+h*ρ)*c := by
  rw [max_eq_left ha, max_eq_left hv] at ht
  rw [show A/(2*(1/(2*L))) = A*L by field_simp, show 1/(2*L)*E = E/(2*L) by ring]
  linarith only [ht, mul_le_mul_of_nonneg_right hℓ (mul_nonneg ha hL.le),
    mul_le_mul_of_nonneg_left hr (mul_nonneg hh hc)]

variable {n k : ℕ} [NeZero n] {i : Fin n} {q : Fin n → ℂ} {D U b L ρ ℓ : ℝ}

theorem arcU_pos (hk : k ∈ layers n) : 0 < arcU n k := by
  obtain ⟨hk₀,hk₁⟩ := mem_layers.mp hk
  exact div_pos (sin_angle_pos hk₀ hk₁) (sin_angle_pos (by decide) (by omega))

set_option maxHeartbeats 800000 in
theorem Edges.test (hq : Edges i k q) (hn : 16 ≤ n) (hk : k ∈ layers n)
    (hℓ : ℓ ≤ radiusTop n) (hr : 1-D/((n : ℝ)*n) ≤ ρ)
    (hb : 0 < b) (hbπ : b < π/2) (hL : 0 < L) (ht : Sufficient n k D U b L) :
    AngleTest (centered i k (k/(n : ℝ)) (arcU n k/n) b q)
      U (deviationTop n D) ρ ℓ (arcU n k) (arcU n k) b := by
  let s := (k : ℝ)/n
  let d := arcU n k/n
  let P := cos b
  let Q := sin b+2*L*d
  let F := L*(1-2*s)
  obtain ⟨hk₀,hk₁⟩ := mem_layers.mp hk
  have hn' : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hs : (n : ℝ)*s = k := mul_div_cancel₀ _ hn'.ne'
  have hd : (n : ℝ)*d = arcU n k := mul_div_cancel₀ _ hn'.ne'
  have hs₀ : 0 ≤ s := div_nonneg (Nat.cast_nonneg k) hn'.le
  have hs₁ : 0 ≤ 1-s := sub_nonneg.mpr ((div_le_one hn').mpr
    (by exact_mod_cast (show k ≤ n by omega)))
  have hP : 0 ≤ P := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hbπ.le
  have hS : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi hb.le (by linarith [pi_pos])
  have hu := arcU_pos hk
  have hd₀ : 0 < d := div_pos hu hn'
  have hQ : 0 ≤ Q := add_nonneg hS (by positivity)
  obtain ⟨M,hceil,hcost⟩ := ht
  refine ⟨1/(2*L), L*(s*(1-s)-d^2), M, value i k s P Q F d q,
    by positivity, hceil.nonneg, hq.tangent hL s d b, hq.value_zero hk₀ (by omega) hs hd P Q F,
    hq.value_le hn hk hs₀ hs₁ hP hQ hceil, ?_⟩
  have hA := hq.centered_energy hk₀ (by omega) hs hd b
  have hV := hq.value_spread hk₀ (by omega) hs hd P Q F
  have hA₀ : 0 ≤ (k : ℝ)*(1-s) - arcU n k*d := by
    rw [← hA]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  have hV₀ : 0 ≤ spread P Q F (k*(1-s)) ((1-2*s)*arcU₂ n k) (1-2*s) (arcU n k) d := by
    rw [← hV]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  rw [hA,hV]
  exact scale_bound hS hu.le hL hℓ hr hA₀ hV₀ hcost

theorem control_test {z : Fin n → ℂ} (hn : 16 ≤ n) (hk : k ∈ layers n)
    (he : EdgeControl z (regular n) U (deviationTop n D) ρ ℓ)
    (hℓ : ℓ ≤ radiusTop n) (hr : 1-D/((n : ℝ)*n) ≤ ρ)
    (hb : 0 < b) (hbπ : b < π/2) (hL : 0 < L) (ht : Sufficient n k D U b L)
    (i : Fin n) : |(ratio z k i).arg| < b := by
  obtain ⟨hk₀,hk₁⟩ := mem_layers.mp hk
  have hq := edges i hn hk
  refine he.angle (L := arcU n k) (by omega) (regular_gap_ne hk i) (arcU_pos hk) hb.le ?_ ?_
  · have h := fun j => arcPhase_eq i j (by omega) hk
    simp only [arcU_eq n hk₀] at h
    rw [centered_direction _ _ _ _ h]
    exact hq.test hn hk hℓ hr hb hbπ hL ht
  · have h := fun j => arcPhase_eq_conj i j (by omega) hk
    simp only [arcU_eq n hk₀] at h
    rw [centered_direction _ _ _ _ h]
    exact hq.conjugate.test hn hk hℓ hr hb hbπ hL ht

end Erdos1045.Cone.SmallCaps

