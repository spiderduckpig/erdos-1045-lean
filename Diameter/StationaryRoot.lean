module

public import Diameter.StationaryJacobian
public import Diameter.StationaryLinear
public import Diameter.StationaryDerivative
import Diameter.BuildGroup0004

/-! # Verification of a stationary root and its nonsingular Jacobian -/

@[expose] public section

noncomputable section

open Complex Metric Matrix Filter Asymptotics
open scoped ComplexConjugate Topology

namespace Erdos1045.Stationary

variable {n : ℕ} {e : Edges n} {w : Fin n → ℂ} {c x y : State n}

/-- The first variation is the actual Fréchet derivative wherever every chord
has a strictly positive margin above the separation used in the estimate. -/
theorem hasFDerivAt_kkt (e : Edges n) (w : Fin n → ℂ)
    (hn : n ≤ 126) {r : ℝ} (hr : 1/50 < r) (hs : Separated c r) :
    HasFDerivAt (kkt e w) (act (jac e w c)) c := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  let δ := min ((r - 1/50) / 4) (ε / 1100000000)
  have hδ : 0 < δ := lt_min (div_pos (sub_pos.mpr hr) (by norm_num)) (by positivity)
  have hδ₁ : 1/50 + 4 * δ ≤ r := by
    linarith only [show δ ≤ (r - 1/50) / 4 from min_le_left _ _]
  have hδ₂ : 1100000000 * δ ≤ ε := by
    linarith only [show δ ≤ ε / 1100000000 from min_le_right _ _]
  have hh : Separated c (1/50 + 4 * δ) := fun i j hij => hδ₁.trans (hs i j hij)
  have hb := Remainder.kkt e w hn hδ.le hh
  filter_upwards [closedBall_mem_nhds c hδ] with z hz
  exact (hb z hz c (mem_closedBall_self hδ.le)).trans
    (mul_le_mul_of_nonneg_right hδ₂ (norm_nonneg _))

/-- A variation bound also controls every interior derivative. -/
theorem Remainder.derivative {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ι → ℝ} {J D : Matrix ι ι ℝ} {c y : ι → ℝ} {h b : ℝ}
    (hr : Remainder f J c h b) (hb : 0 ≤ b) (hy : y ∈ ball c h)
    (hf : HasFDerivAt f (act D) y) (v : ι → ℝ) :
    ‖D *ᵥ v - J *ᵥ v‖ ≤ b * ‖v‖ := by
  have hle : ‖act D - act J‖ ≤ b := by
    apply (hf.sub (act J).hasFDerivAt).le_of_lip' hb
    filter_upwards [closedBall_mem_nhds_of_mem hy] with z hz
    have h := hr z hz y (ball_subset_closedBall hy)
    rw [mulVec_sub, sub_sub_sub_comm] at h
    exact h
  have hi := (act D - act J).le_of_opNorm_le hle v
  exact hi

theorem bijective_of_variation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J D E : Matrix ι ι ℝ} {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hq : d + a * b < 1)
    (hE : RowBound E a) (hD : RowBound (1 - E * J) d)
    (hvar : ∀ v, ‖D *ᵥ v - J *ᵥ v‖ ≤ b * ‖v‖) :
    Function.Bijective D.mulVec := by
  have hinj : Function.Injective D.mulVecLin := by
    intro u v huv
    have hz : D *ᵥ (u-v) = 0 := by
      rw [mulVec_sub]
      exact sub_eq_zero.mpr huv
    have h : ‖u - v‖ ≤ (d + a * b) * ‖u - v‖ := by
      have hid : (u-v) = (1 - E * J) *ᵥ (u-v) - E *ᵥ (D *ᵥ (u-v) - J *ᵥ (u-v)) := by
        rw [hz, sub_mulVec, one_mulVec, mulVec_sub E, mulVec_zero, mulVec_mulVec]
        abel
      calc
        ‖u-v‖ = ‖(1 - E * J) *ᵥ (u-v) - E *ᵥ (D *ᵥ (u-v) - J *ᵥ (u-v))‖ := congrArg _ hid
        _ ≤ _ := by
          refine (norm_sub_le _ _).trans ?_
          rw [add_mul, mul_assoc]
          exact add_le_add (hD.apply hd _) ((hE.apply ha _).trans
            (mul_le_mul_of_nonneg_left (hvar _) ha))
    by_contra hne
    exact (mul_lt_mul_of_pos_right hq (norm_sub_pos_iff.mpr hne)).not_ge
      (by simpa only [one_mul] using h)
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- Radius used for the balanced diameter systems. -/
def radius : ℝ := 1 / 10^23

theorem radius_pos : 0 < radius := by norm_num [radius]

/-- The only numerical inputs are center values, center derivatives, a matrix and
separation at the center. All analytic estimates hold uniformly on the cube. -/
structure RootTest (e : Edges n) (w : Fin n → ℂ) (c : State n)
    (E : Matrix (Idx n) (Idx n) ℝ) : Prop where
  order : n ≤ 126
  separated : Separated c (21/1000)
  norm : RowBound E (10^10)
  defect : RowBound (1 - E * jac e w c) (1/10)
  residual : ‖E *ᵥ kkt e w c‖ ≤ radius/4

variable {E : Matrix (Idx n) (Idx n) ℝ}

theorem RootTest.existsUnique (ht : RootTest e w c E) :
    ∃! y, y ∈ closedBall c radius ∧ kkt e w y = 0 := by
  have hs : Separated c (1/50 + 4 * radius) := fun i j hij =>
    le_trans (by norm_num [radius]) (ht.separated i j hij)
  refine existsUnique_zero radius_pos.le (by norm_num : (0:ℝ) ≤ 10^10)
    (by norm_num [radius] : 0 ≤ 1100000000 * radius) (by norm_num : (0:ℝ) ≤ 1/10)
    (by norm_num [radius]) ht.norm ht.defect (ht.residual.trans ?_)
    (Remainder.kkt e w ht.order radius_pos.le hs)
  norm_num [radius]

theorem RootTest.separated_cube (ht : RootTest e w c E) (hx : x ∈ closedBall c radius) :
    Separated x (21/1000 - 4 * radius) := ht.separated.cube hx

theorem RootTest.injective (ht : RootTest e w c E) (hx : x ∈ closedBall c radius) :
    Function.Injective (points x) := (ht.separated_cube hx).injective (by norm_num [radius])

theorem RootTest.derivative (ht : RootTest e w c E) (hx : x ∈ closedBall c radius) :
    HasFDerivAt (kkt e w) (act (jac e w x)) x :=
  hasFDerivAt_kkt e w ht.order (by norm_num [radius]) (ht.separated_cube hx)

/-- An enlarged domain gives a derivative estimate up to every face of the closed cube. -/
theorem RootTest.jac_bijective (ht : RootTest e w c E) (hx : x ∈ closedBall c radius) :
    Function.Bijective (jac e w x).mulVec := by
  have hx' : x ∈ ball c (2 * radius) := by
    rw [mem_ball]
    exact (mem_closedBall.mp hx).trans_lt (by linarith [radius_pos])
  have hs : Separated c (1/50 + 4 * (2 * radius)) := fun i j hij =>
    le_trans (by norm_num [radius]) (ht.separated i j hij)
  have hr := Remainder.kkt e w ht.order (by norm_num [radius] : 0 ≤ 2 * radius) hs
  exact bijective_of_variation (by norm_num) (by norm_num) (by norm_num [radius]) ht.norm
    ht.defect (hr.derivative (by norm_num [radius]) hx' (ht.derivative hx))

theorem dforce_of_same_points (e : Edges n) (w : Fin n → ℂ) (hxy : points x = points y)
    (i : Fin n) : dforce e w x (x-y) i = force e w x i - force e w y i := by
  have hp : points (x-y) = 0 := by
    funext j
    rw [points_sub, hxy, sub_self, Pi.zero_apply]
  have hc : contactForce e (points x) (weights (x-y)) i =
      contactForce e (points x) (weights x) i - contactForce e (points y) (weights y) i := by
    simp only [hxy, contactForce, weights_sub, ofReal_sub, sub_mul, sub_div, ← scatter_sub,
      Finset.sum_sub_distrib]
  have hz : contactForce e 0 (weights x) i = 0 := by
    simp [contactForce, chord, scatter]
  have hl : dlogForce (points x) 0 i = 0 := by simp [dlogForce]
  rw [dforce, hp, hl, hz, hc, gaugeForce_sub, force, force, hxy]
  abel

/-- At a nonsingular stationary point the multiplier tuple is globally unique
for those vertices, even among roots outside the certified cube. -/
theorem eq_of_same_points (hx : kkt e w x = 0) (hy : kkt e w y = 0)
    (hj : Function.Injective (jac e w x).mulVec) (hxy : points x = points y) : x = y := by
  have hp : points (x-y) = 0 := by
    funext j
    rw [points_sub, hxy, sub_self, Pi.zero_apply]
  have hf : dforce e w x (x-y) = 0 := by
    funext i
    rw [dforce_of_same_points e w hxy, force_eq_zero hx, force_eq_zero hy, sub_self, Pi.zero_apply]
  apply sub_eq_zero.mp
  apply hj
  rw [mulVec_zero, jac_mulVec, dkkt, hp, hf]
  funext j
  rcases j with ⟨i,b⟩ | (k | k) <;> simp [pack, coord, chord, gaugeRow]

theorem RootTest.unique_multipliers (ht : RootTest e w c E) (hxc : x ∈ closedBall c radius)
    (hx : kkt e w x = 0) (hy : kkt e w y = 0) (hxy : points x = points y) : x = y :=
  eq_of_same_points hx hy (ht.jac_bijective hxc).1 hxy

/-- Both orientations of a prescribed contact represent the same diameter. -/
def Incident (e : Edges n) (i j : Fin n) : Prop :=
  ∃ k, e k = (i,j) ∨ e k = (j,i)

theorem contact_length (hx : kkt e w x = 0) {i j : Fin n} (hp : Incident e i j) :
    ‖points x i - points x j‖ = 2 := by
  obtain ⟨k, hk⟩ := hp
  have he := contact_eq_two hx k
  rcases hk with hk | hk
  · rw [hk] at he
    exact he
  · rw [hk] at he
    rw [norm_sub_rev]
    exact he

/-- Strict slack at the center for every non-contact propagates to the root. -/
theorem feasible_of_slack (hx : kkt e w x = 0) (hxc : x ∈ closedBall c radius)
    (hs : ∀ i j, ¬ Incident e i j → ‖points c i - points c j‖ + 4 * radius < 2) :
    Feasible (points x) ∧ ∀ i j, ‖points x i - points x j‖ = 2 ↔ Incident e i j := by
  have hlt (i j) (h : ¬ Incident e i j) : ‖points x i - points x j‖ < 2 := by
    have h₁ := norm_chord_sub_le_of_mem hxc (i,j)
    change ‖points x i - points x j - (points c i - points c j)‖ ≤ 4 * radius at h₁
    linarith only [hs i j h, h₁, norm_sub_norm_le (points x i - points x j)
      (points c i - points c j)]
  constructor
  · intro i j
    by_cases hij : Incident e i j
    · exact (contact_length hx hij).le
    · exact (hlt i j hij).le
  · intro i j
    exact ⟨fun he => by_contra fun h => (hlt i j h).ne he, contact_length hx⟩

end Erdos1045.Stationary
