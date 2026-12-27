module

public import Diameter.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterIntervalComplex

/-! # Verification of isolated roots in a closed coordinate cube -/

@[expose] public section

noncomputable section

open Matrix Metric
open scoped NNReal

namespace Erdos1045.Stationary

variable {ι : Type*} [Fintype ι]

/-- Maximum absolute row sum at most `a`. -/
def RowBound (A : Matrix ι ι ℝ) (a : ℝ) : Prop :=
  ∀ i, ∑ j, |A i j| ≤ a

theorem RowBound.apply {A : Matrix ι ι ℝ} {a : ℝ} (hA : RowBound A a)
    (ha : 0 ≤ a) (x : ι → ℝ) : ‖A *ᵥ x‖ ≤ a * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg ha (norm_nonneg x))).2 fun i => ?_
  change ‖∑ j, A i j * x j‖ ≤ _
  calc
    _ ≤ ∑ j, ‖A i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, |A i j| * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Real.norm_eq_abs (A i j)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ ≤ a * ‖x‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hA i) (norm_nonneg x)

/-- The center error and a Lipschitz bound certify an isolated fixed point. -/
theorem existsUnique_fixedPoint {c : ι → ℝ} {h q : ℝ} (hh : 0 ≤ h)
    (hq : 0 ≤ q) (hq' : q < 1) (g : (ι → ℝ) → ι → ℝ)
    (hc : ‖g c - c‖ ≤ (1 - q) * h)
    (hg : ∀ x ∈ closedBall c h, ∀ y ∈ closedBall c h, ‖g x - g y‖ ≤ q * ‖x - y‖) :
    ∃! y, y ∈ closedBall c h ∧ g y = y := by
  have hcc : c ∈ closedBall c h := mem_closedBall_self hh
  have hmaps : Set.MapsTo g (closedBall c h) (closedBall c h) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    calc
      ‖g x - c‖ ≤ ‖g x - g c‖ + ‖g c - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ q * h + (1 - q) * h := add_le_add
        ((hg x (by rwa [mem_closedBall, dist_eq_norm]) c hcc).trans
          (mul_le_mul_of_nonneg_left hx hq)) hc
      _ = h := by ring
  let k : ℝ≥0 := ⟨q, hq⟩
  have hLip : LipschitzOnWith k g (closedBall c h) :=
    lipschitzOnWith_iff_norm_sub_le.mpr hg
  have hcon : ContractingWith k (hmaps.restrict g _ _) :=
    ⟨show k < 1 from hq', hmaps.lipschitzOnWith_iff_restrict.mp hLip⟩
  obtain ⟨y, hy, hgy, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmaps hcon hcc (edist_ne_top _ _)
  refine ⟨y, ⟨hy, hgy⟩, ?_⟩
  rintro x ⟨hx, hxg⟩
  have hxy := hg x hx y hy
  rw [hxg, hgy.eq] at hxy
  by_contra hne
  exact (mul_lt_mul_of_pos_right hq' (norm_sub_pos_iff.mpr hne)).not_ge
    (by simpa only [one_mul] using hxy)

variable [DecidableEq ι]

/-- No inverse needs to be supplied. A left preconditioner with defect below one
certifies that both square matrices give bijective maps. -/
theorem bijective_of_defect {E J : Matrix ι ι ℝ} {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    (hD : RowBound (1 - E * J) d) :
    Function.Bijective E.mulVec ∧ Function.Bijective J.mulVec := by
  have hinj : Function.Injective (E * J).mulVecLin := by
    intro x y hxy
    have hb := hD.apply hd (x - y)
    change (E * J) *ᵥ x = (E * J) *ᵥ y at hxy
    rw [sub_mulVec, one_mulVec, mulVec_sub, hxy, sub_self, sub_zero] at hb
    by_contra hne
    exact (mul_lt_mul_of_pos_right hd' (norm_sub_pos_iff.mpr hne)).not_ge
      (by simpa only [one_mul] using hb)
  have hsurj : Function.Surjective E.mulVecLin := by
    intro y
    obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj y
    refine ⟨J *ᵥ x, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec]
    exact hx
  have hj : Function.Injective J.mulVecLin := by
    intro x y hxy
    apply hinj
    rw [mulVecLin_apply, mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg E.mulVec hxy
  exact ⟨⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩,
    ⟨hj, LinearMap.surjective_of_injective hj⟩⟩

/-- Two-point remainder control on the whole cube, with any fixed linearization. -/
def Remainder (f : (ι → ℝ) → ι → ℝ) (J : Matrix ι ι ℝ) (c : ι → ℝ) (h b : ℝ) : Prop :=
  ∀ x ∈ closedBall c h, ∀ y ∈ closedBall c h,
    ‖f x - f y - J *ᵥ (x - y)‖ ≤ b * ‖x - y‖

/-- A root certificate with a preconditioner, its center defect and a two-point remainder. -/
theorem existsUnique_zero {c : ι → ℝ} {h a b d : ℝ}
    {f : (ι → ℝ) → ι → ℝ} {E J : Matrix ι ι ℝ}
    (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hq : d + a * b < 1)
    (hE : RowBound E a) (hD : RowBound (1 - E * J) d)
    (hc : ‖E *ᵥ f c‖ ≤ (1 - (d + a * b)) * h) (hr : Remainder f J c h b) :
    ∃! y, y ∈ closedBall c h ∧ f y = 0 := by
  have hq0 := add_nonneg hd (mul_nonneg ha hb)
  have hdinj := (bijective_of_defect hd
    (lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg ha hb)) hq) hD).1.1
  let g : (ι → ℝ) → ι → ℝ := fun x => x - E *ᵥ f x
  have hg : ∀ x ∈ closedBall c h, ∀ y ∈ closedBall c h,
      ‖g x - g y‖ ≤ (d + a * b) * ‖x - y‖ := by
    intro x hx y hy
    have hid : g x - g y = (1 - E * J) *ᵥ (x - y) -
        E *ᵥ (f x - f y - J *ᵥ (x - y)) := by
      simp only [g, sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec]
      abel
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul, mul_assoc]
    exact add_le_add (hD.apply hd _)
      ((hE.apply ha _).trans (mul_le_mul_of_nonneg_left (hr x hx y hy) ha))
  have hgc : ‖g c - c‖ ≤ (1 - (d + a * b)) * h := by
    have : g c - c = -(E *ᵥ f c) := by dsimp [g]; abel
    rwa [this, norm_neg]
  obtain ⟨y, ⟨hy, hfy⟩, huniq⟩ := existsUnique_fixedPoint hh hq0 hq g hgc hg
  refine ⟨y, ⟨hy, hdinj ?_⟩, ?_⟩
  · change y - E *ᵥ f y = y at hfy
    rw [mulVec_zero]
    exact sub_eq_self.mp hfy
  · rintro x ⟨hx, hfx⟩
    exact huniq x ⟨hx, by simp [g, hfx]⟩

end Erdos1045.Stationary
