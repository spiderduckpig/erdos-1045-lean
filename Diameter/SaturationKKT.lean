module

public import Diameter.Defs
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterSecantTicks102

@[expose] public section

noncomputable section

namespace Erdos1045.Saturation

/-- First-order multipliers for a finite family of linear constraints.
Only the coordinates in `s` are constrained. The direction `p` points strictly
outwards on every active constraint and increases the objective. -/
theorem finite_multipliers {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (A : V →ₗ[ℝ] (ι → ℝ)) (F : V →ₗ[ℝ] ℝ) (s : Set ι) (p : V)
    (hp : 0 < F p) (hA : ∀ i ∈ s, 0 < A p i)
    (h : ∀ v, (∀ i ∈ s, A v i < 0) → F v ≤ 0) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i ∉ s, μ i = 0) ∧
      ∀ v, F v = ∑ i, μ i * A v i := by
  classical
  let C : Set (ι → ℝ) := s.pi fun _ => Set.Iio 0
  let D := A '' {v | 0 < F v}
  have hc : Convex ℝ C := convex_pi fun _ _ => convex_Iio _
  have ho : IsOpen C := isOpen_set_pi s.toFinite fun _ _ => isOpen_Iio
  have hd : Convex ℝ D := (convex_halfSpace_gt F.isLinear 0).linear_image A
  have hdis : Disjoint C D := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨v, hv, rfl⟩
    exact not_lt_of_ge (h v hx) hv
  obtain ⟨f, u, hu, hl⟩ := geometric_hahn_banach_open hc ho hd hdis
  have hu' : -f (A p) < u := by
    rw [← map_neg]
    exact hu _ (fun i hi => neg_neg_of_pos (hA i hi))
  have hl' : u ≤ f (A p) := hl _ ⟨p, hp, rfl⟩
  have hf : 0 < f (A p) := by linarith
  have hnonneg (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) : 0 ≤ f x := by
    by_contra! hneg
    let t := (-u - f (A p)) / f x
    have ht : 0 ≤ t := div_nonneg_of_nonpos (by linarith) hneg.le
    have hx' : -A p - t • x ∈ C := by
      intro i hi
      change -A p i - t * x i < 0
      exact sub_neg.mpr ((neg_neg_of_pos (hA i hi)).trans_le (mul_nonneg ht (hx i hi)))
    have hh := hu _ hx'
    rw [map_sub, map_neg, map_smul, smul_eq_mul] at hh
    have he : t * f x = -u - f (A p) := div_mul_cancel₀ _ hneg.ne
    linarith
  have hker (v : V) (hv : F v = 0) : f (A v) = 0 := by
    by_contra hn
    let t := (u - f (A p) - 1) / f (A v)
    have hv' : A (p + t • v) ∈ D :=
      ⟨p + t • v, by change 0 < F (p + t • v); simpa [hv] using hp, rfl⟩
    have hh := hl _ hv'
    rw [map_add, map_smul, map_add, map_smul, smul_eq_mul] at hh
    have he : t * f (A v) = u - f (A p) - 1 := div_mul_cancel₀ _ hn
    linarith
  let e : ι → ι → ℝ := fun i j => if i = j then 1 else 0
  have he (i : ι) : 0 ≤ f (e i) := hnonneg _ (fun j _ => by by_cases h : i = j <;> simp [e, h])
  let c := F p / f (A p)
  have hc' : 0 ≤ c := (div_pos hp hf).le
  refine ⟨fun i => c * f (e i), fun i => mul_nonneg hc' (he i), ?_, ?_⟩
  · intro i hi
    have hneg : 0 ≤ f (-e i) := by
      apply hnonneg
      intro j hj
      have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      simp [e, hij]
    rw [map_neg] at hneg
    change c * f (e i) = 0
    rw [le_antisymm (neg_nonneg.mp hneg) (he i), mul_zero]
  · intro v
    have hb : (∑ i, A v i • e i) = A v := by
      funext j
      simp [Finset.sum_apply, e, smul_eq_mul]
    have hv := hker (v - (F v / F p) • p) (by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne', sub_self])
    rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hv
    calc
      F v = c * f (A v) := by
        rw [hv]
        dsimp [c]
        field_simp
      _ = c * f (∑ i, A v i • e i) := by rw [hb]
      _ = ∑ i, c * f (e i) * A v i := by
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring

end Erdos1045.Saturation
