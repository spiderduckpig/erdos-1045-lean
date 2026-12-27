module

public import Diameter.ConeBridge
public import Diameter.PerimeterUniform
import Diameter.BuildGroup0279

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Finset OddCase Perimeter

theorem uniform_certified {n : ℕ} [NeZero n] (hn : 128 ≤ n) (he : Even n) :
    CertifiedPrefix n :=
  certified hn he fun h =>
    QuarterPrices.of_uniform (by norm_num) (uniform_prefix h.le)

variable {m : ℕ} [NeZero m] {z : Fin (2*m) → ℂ}

/-- Even-order log gain after the prefix comparison and the perimeter bound. -/
theorem uniform_bound (hn : 128 ≤ 2*m) (ho : BoundaryOrder z)
    (hf : Feasible z) (hi : Function.Injective z) (hg : Word.Gauge z) :
    logRatio z ≤ 1.235 * 0.64 - 0.66 * V z 1 1 -
      0.052 * (deficit z - deficit z ^ 2 / (2 * ((2*m : ℕ) : ℝ)^2)) :=
  prefix_of_bridge hn (uniform_certified hn (even_two_mul m)) ho hf hi hg

theorem perimeter_interval (hn : 128 ≤ 2*m) (ho : BoundaryOrder z)
    (hf : Feasible z) (hi : Function.Injective z) (ht : 0 < logRatio z) :
    1 ≤ sideRadius z ∧ sideRadius z ≤ 1.0004 := by
  have he := even_two_mul m
  obtain ⟨c,β,p,_,hp,hs⟩ := uniform_certified hn he
  have hr := reflected_bound (by omega) hf ho
  have ht' := even_bound (by omega) he hp hs ho hf hi hr
  have hw : 0 ≤ ∑ j ∈ layers (2*m), shortWeight (2*m) (2*m/4) c j := by
    apply sum_nonneg
    intro j hj
    unfold shortWeight
    split
    · rename_i hj'
      have := hp.nonneg j (mem_Icc.mpr ⟨(mem_layers.mp hj).1, hj'⟩)
      positivity
    · exact le_rfl
  have hq : 0 ≤ 1 - ‖Spectral.hat (cyclic z) 1‖^2 := by
    unfold cyclic
    unfold Function.comp at hr
    linarith only [hr, sq_nonneg ‖Spectral.hat (fun i => z ((ZMod.finEquiv (2*m)).symm i)) (-1)‖]
  have hy : 0 ≤ Y z 1 1 := by
    by_contra! h
    unfold logRatio at ht
    linarith only [ht', ht, mul_nonpos_of_nonneg_of_nonpos hw h.le,
      V_nonneg hi one_pos (by omega : 0 < 1) (by omega : 1 ≤ 2*m/2),
      mul_nonneg (sq_nonneg ((2*m : ℕ) : ℝ)) hq]
  have hn' : (128:ℝ) ≤ ((2*m : ℕ):ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < ((2*m : ℕ):ℝ) := by linarith
  have hb := perimeter_budget hn ho hf
  constructor
  · have h := edge_eq (by omega : 2 ≤ 2*m) z
    rw [edgeAngle, angular_eq z (mem_layers.mpr ⟨by omega, by omega⟩), mul_add,
      mul_div_cancel₀ _ hn₀.ne'] at h
    exact le_of_mul_le_mul_left (by linarith only [h, mul_nonneg hn₀.le hy] :
      ((2*m : ℕ):ℝ)^2 * 1 ≤ ((2*m : ℕ):ℝ)^2 * sideRadius z) (by positivity)
  · apply le_of_mul_le_mul_left _ (show 0 < ((2*m : ℕ):ℝ)^2 by positivity)
    linarith only [hb, (sq_le_sq₀ (by norm_num) hn₀.le).mpr hn']

theorem deficit_le_edge (hn : 128 ≤ 2*m) (ho : BoundaryOrder z)
    (hf : Feasible z) (hi : Function.Injective z) (ht : 0 < logRatio z) :
    deficit z ≤ edgeAngle z := by
  rw [edge_eq (by omega : 2 ≤ 2*m)]
  exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _)
    (sub_nonneg.mpr (perimeter_interval hn ho hf hi ht).1))

end Erdos1045.Cone
