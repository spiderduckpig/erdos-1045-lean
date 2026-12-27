module

public import Diameter.StationaryRemainder
import Diameter.BuildAfterStationaryLinear

/-! # The linearized stationary system as a square matrix -/

@[expose] public section

noncomputable section

open Complex Metric Matrix
open scoped ComplexConjugate

namespace Erdos1045.Stationary

variable {n : ℕ}

theorem dlogForce_sub (z : Fin n → ℂ) (x y : State n) (i : Fin n) :
    dlogForce z (points (x-y)) i =
      dlogForce z (points x) i - dlogForce z (points y) i := by
  unfold dlogForce
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [points_sub, points_sub, sub_sub_sub_comm, mul_sub, sub_div, map_sub]

theorem dforce_sub (e : Edges n) (w : Fin n → ℂ) (c x y : State n) (i : Fin n) :
    dforce e w c (x-y) i = dforce e w c x i - dforce e w c y i := by
  have h₁ : contactForce e (points (x-y)) (weights c) i =
      contactForce e (points x) (weights c) i - contactForce e (points y) (weights c) i := by
    simp only [contactForce, chord_sub, mul_sub, sub_div, ← scatter_sub,
      Finset.sum_sub_distrib]
  have h₂ : contactForce e (points c) (weights (x-y)) i =
      contactForce e (points c) (weights x) i - contactForce e (points c) (weights y) i := by
    simp only [contactForce, weights_sub, ofReal_sub, sub_mul, sub_div, ← scatter_sub,
      Finset.sum_sub_distrib]
  simp only [dforce, dlogForce_sub, gaugeForce_sub, h₁, h₂]
  abel

theorem dkkt_sub (e : Edges n) (w : Fin n → ℂ) (c x y : State n) :
    dkkt e w c (x-y) = dkkt e w c x - dkkt e w c y := by
  funext i
  rcases i with ⟨i,b⟩ | (k | k)
  · change coord (dforce e w c (x-y) i) b = coord (dforce e w c x i) b -
      coord (dforce e w c y i) b
    rw [dforce_sub]
    cases b <;> rfl
  · simp only [dkkt, pack, Sum.elim_inr, Sum.elim_inl, Pi.sub_apply, chord_sub,
      sub_mul, sub_re]
    ring
  · exact gaugeRow_sub w x y k

theorem points_smul (a : ℝ) (x : State n) (i : Fin n) :
    points (a • x) i = a * points x i := by
  rw [ofReal_mul']
  rfl

theorem weights_smul (a : ℝ) (x : State n) (i : Fin n) :
    weights (a • x) i = a * weights x i := rfl

theorem gauges_smul (a : ℝ) (x : State n) (i : Fin 3) :
    gauges (a • x) i = a * gauges x i := rfl

theorem chord_smul (a : ℝ) (x : State n) (p : Fin n × Fin n) :
    chord (points (a • x)) p = a * chord (points x) p := by
  rw [chord, points_smul, points_smul, ← mul_sub]
  rfl

theorem scatter_mul (p : Fin n × Fin n) (a z : ℂ) (i : Fin n) :
    scatter p (a * z) i = a * scatter p z i := by
  unfold scatter
  split_ifs <;> ring

theorem dforce_smul (e : Edges n) (w : Fin n → ℂ) (c x : State n) (a : ℝ) (i : Fin n) :
    dforce e w c (a • x) i = a * dforce e w c x i := by
  have h₀ : dlogForce (points c) (points (a • x)) i =
      a * dlogForce (points c) (points x) i := by
    unfold dlogForce
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [points_smul, points_smul, ← mul_sub, mul_left_comm, mul_div_assoc, map_mul,
      conj_ofReal]
  have h₁ : contactForce e (points (a • x)) (weights c) i =
      a * contactForce e (points x) (weights c) i := by
    unfold contactForce
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [chord_smul, mul_left_comm, mul_div_assoc, scatter_mul]
  have h₂ : contactForce e (points c) (weights (a • x)) i =
      a * contactForce e (points c) (weights x) i := by
    unfold contactForce
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [weights_smul, ofReal_mul, mul_assoc, mul_div_assoc, scatter_mul]
  have h₃ : gaugeForce w (gauges (a • x)) i = a * gaugeForce w (gauges x) i := by
    simp only [gaugeForce, gauges_smul, ofReal_mul, mul_assoc, Finset.mul_sum]
  simp only [dforce, h₀, h₁, h₂, h₃, mul_sub, mul_add]

theorem dkkt_smul (e : Edges n) (w : Fin n → ℂ) (c x : State n) (a : ℝ) :
    dkkt e w c (a • x) = a • dkkt e w c x := by
  funext i
  rcases i with ⟨i,b⟩ | (k | k)
  · change coord (dforce e w c (a • x) i) b = a * coord (dforce e w c x i) b
    rw [dforce_smul]
    cases b
    · exact re_ofReal_mul _ _
    · exact im_ofReal_mul _ _
  · simp only [dkkt, pack, Sum.elim_inr, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, chord_smul,
      mul_assoc, re_ofReal_mul]
    ring
  · change gaugeRow w (points (a • x)) k = a * gaugeRow w (points x) k
    simp only [gaugeRow, points_smul, mul_assoc, re_ofReal_mul, mul_neg, Finset.mul_sum]

def linearization (e : Edges n) (w : Fin n → ℂ) (c : State n) : State n →ₗ[ℝ] State n where
  toFun := dkkt e w c
  map_add' x y := by
    have h := dkkt_sub e w c (x+y) y
    rw [add_sub_cancel_right] at h
    exact (sub_eq_iff_eq_add.mp h.symm)
  map_smul' a x := dkkt_smul e w c x a

/-- The entries are obtained by evaluating the explicit first variation on columns. -/
def jac (e : Edges n) (w : Fin n → ℂ) (c : State n) : Matrix (Idx n) (Idx n) ℝ :=
  LinearMap.toMatrix' (linearization e w c)

theorem jac_apply (e : Edges n) (w : Fin n → ℂ) (c : State n) (i j : Idx n) :
    jac e w c i j = dkkt e w c (Pi.single j 1) i :=
  LinearMap.toMatrix'_apply _ _ _

theorem jac_mulVec (e : Edges n) (w : Fin n → ℂ) (c x : State n) :
    jac e w c *ᵥ x = dkkt e w c x :=
  LinearMap.toMatrix'_mulVec (linearization e w c) x

theorem Remainder.kkt (e : Edges n) (w : Fin n → ℂ) {c : State n} {h : ℝ}
    (hn : n ≤ 126) (hh : 0 ≤ h) (hs : Separated c (1/50 + 4*h)) :
    Remainder (Stationary.kkt e w) (jac e w c) c h (1100000000 * h) := by
  have hs' : ∀ z ∈ closedBall c h, Separated z (1/50) := by
    intro z hz
    simpa only [add_sub_cancel_right] using hs.cube hz
  intro x hx y hy
  rw [jac_mulVec]
  exact kkt_remainder e w hn hh hs' hx hy

end Erdos1045.Stationary
