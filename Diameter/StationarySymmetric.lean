module

public import Diameter.StationaryLinear
public import Diameter.StationaryJacobian
import Diameter.BuildAfterStationaryWide

/-! # Symmetry of the stationary Jacobian -/

@[expose] public section

noncomputable section

open Complex Finset
open scoped ComplexConjugate

namespace Erdos1045.Stationary

variable {n : ℕ}

theorem dlog_symm (z x y : Fin n → ℂ) :
    ∑ i, (x i * conj (dlogForce z y i)).re = ∑ i, (y i * conj (dlogForce z x i)).re := by
  let f (i j : Fin n) :=
    (x i * (-2 * (y i - y j) / (z i - z j)^2)).re -
    (y i * (-2 * (x i - x j) / (z i - z j)^2)).re
  have hf (i j : Fin n) : f i j = -f j i := by
    dsimp only [f]
    rw [← Complex.sub_re, ← Complex.sub_re, ← Complex.neg_re, ← neg_sub (z i) (z j), neg_sq]
    congr 1
    ring
  have hz : (∑ i, ∑ j, f i j) = -(∑ i, ∑ j, f i j) := by
    conv_rhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hf i j
  have h₀ : (∑ i, ∑ j, f i j) = 0 := by linarith
  simp only [f, sum_sub_distrib, sub_eq_zero] at h₀
  simp only [dlogForce, map_sum, conj_conj, Finset.mul_sum, re_sum]
  exact h₀

theorem pair_pack (x : State n) (z : Fin n → ℂ) (l : Fin n → ℝ) (g : Fin 3 → ℝ) :
    ∑ i, x i * pack z l g i = (∑ i, (points x i * conj (z i)).re) +
      ((∑ i, weights x i * l i) + ∑ i, gauges x i * g i) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,pack,
    Sum.elim_inl,Sum.elim_inr,weights,gauges]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp [points, coord, Complex.mul_re] <;> ring

def paired (e : Edges n) (u v : Fin n → ℂ) (l : Fin n → ℝ) : ℝ :=
  ∑ k, l k * ((chord u (e k)).re * (chord v (e k)).re +
    (chord u (e k)).im * (chord v (e k)).im) / 2

theorem paired_symm (e : Edges n) (u v : Fin n → ℂ) (l : Fin n → ℝ) :
    paired e u v l = paired e v u l := by
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem pair_dkkt (e : Edges n) (w : Fin n → ℂ) (c x y : State n) :
    ∑ i, x i * dkkt e w c y i =
      (∑ i, (points x i * conj (dlogForce (points c) (points y) i)).re) -
      paired e (points y) (points x) (weights c) -
      paired e (points c) (points x) (weights y) -
      paired e (points c) (points y) (weights x) +
      (∑ i, gauges y i * gaugeRow w (points x) i) +
      (∑ i, gauges x i * gaugeRow w (points y) i) := by
  have he : (∑ k, weights x k * (-(chord (points y) (e k) *
      conj (chord (points c) (e k))).re / 2)) = -paired e (points c) (points y) (weights x) := by
    rw [paired,← sum_neg_distrib]
    refine sum_congr rfl fun _ _ => ?_
    rw [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [dkkt, pair_pack, he]
  simp only [dforce,map_sub,map_add,mul_sub,mul_add,sub_re,add_re,sum_sub_distrib,
    sum_add_distrib]
  rw [contactForce_pairing,contactForce_pairing,gaugeForce_pairing]
  unfold paired
  ring

theorem dkkt_symmetric (e : Edges n) (w : Fin n → ℂ) (c x y : State n) :
    ∑ i, x i * dkkt e w c y i = ∑ i, y i * dkkt e w c x i := by
  rw [pair_dkkt,pair_dkkt,dlog_symm,paired_symm e (points y) (points x)]
  ring

theorem jac_symmetric (e : Edges n) (w : Fin n → ℂ) (c : State n) (i j : Idx n) :
    jac e w c i j = jac e w c j i := by
  have h := dkkt_symmetric e w c (Pi.single i 1) (Pi.single j 1)
  rw [jac_apply,jac_apply]
  simpa only [Pi.single_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] using h

end Erdos1045.Stationary
