module

public import Diameter.MatrixDirectSector
import Diameter.BuildAfterProjectionDirect

/-!
# The weighted Laplacian on measurements supported at a single slot

Rows supported at distinct slots share exactly one summand. For two
coordinates of one slot the same weighted degree can be reused.
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed.Direct

open Enclosure Sparse

variable {m : ℕ} {ι : Type*} {idx : ι → Fin m}

noncomputable def laplace (w : Fin m → Fin m → ℝ) (u v : Fin m) : ℝ :=
  if u = v then (∑ j ∈ Finset.Iio u, w u j) + ∑ i ∈ Finset.Ioi u, w i u
  else -w (max u v) (min u v)

theorem routed_energy (w : Fin m → Fin m → ℝ) {x : Fin m → ι → ℝ} (hr : Routed idx x)
    (p q : ι) :
    energyMatrix w x p q = (x (idx p) p * x (idx q) q) * laplace w (idx p) (idx q) := by
  let f := fun i j => w i j * ((x i p - x j p) * (x i q - x j q))
  have hf : ∀ i j, j < i → f i j ≠ 0 → incident (idx p) (idx q) i j := by
    intro i j _ hne
    constructor
    · by_contra! h
      exact hne (by simp [f, hr i p h.1, hr j p h.2])
    · by_contra! h
      exact hne (by simp [f, hr i q h.1, hr j q h.2])
  simp only [energyMatrix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, square, outer,
    Pi.sub_apply]
  change (∑ i, ∑ j ∈ Finset.Iio i, f i j) = _
  by_cases he : idx p = idx q
  · rw [← he] at hf
    rw [diagonal_sum _ _ hf, laplace, ite_eq_left he, ← he, mul_add, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have h := (Finset.mem_Iio.mp hj).ne'
      simp only [f, hr j p h, hr j q (he ▸ h), sub_zero]
      ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have h := (Finset.mem_Ioi.mp hi).ne
      simp only [f, hr i p h, hr i q (he ▸ h), zero_sub]
      ring
  · rw [offdiag_sum he _ hf, laplace, ite_eq_right he]
    rcases lt_or_gt_of_ne he with h | h
    · simp only [f, max_eq_right h.le, min_eq_left h.le, hr _ p h.ne, hr _ q h.ne']
      ring
    · simp only [f, max_eq_left h.le, min_eq_right h.le, hr _ p h.ne', hr _ q h.ne]
      ring

def laplaceFixed (W : Fin m → Fin m → Ball) (u v : Fin m) : Ball :=
  if u = v then sum (Finset.Iio u) (W u) + sum (Finset.Ioi u) (fun i => W i u)
  else -W (max u v) (min u v)

theorem valid_laplace {W : Fin m → Fin m → Ball} {w : Fin m → Fin m → ℝ}
    (hw : ∀ i j, j < i → Holds (W i j) scale (w i j)) (u v : Fin m) :
    Holds (laplaceFixed W u v) scale (laplace w u v) := by
  rw [laplaceFixed, laplace]
  split
  · exact (holds_sum (fun j hj => hw _ _ (Finset.mem_Iio.mp hj))).add
      (holds_sum (fun i hi => hw _ _ (Finset.mem_Ioi.mp hi)))
  · next he =>
    apply Holds.neg
    apply hw
    rcases lt_or_gt_of_ne he with h|h
    · exact lt_of_le_of_lt (min_le_left _ _) (h.trans_le (le_max_right _ _))
    · exact lt_of_le_of_lt (min_le_right _ _) (h.trans_le (le_max_left _ _))

def sparseEnergy (idx : ι → Fin m) (c : QI) (W : Fin m → Fin m → QI)
    (X : Fin m → ι → Ball) : FTable ι :=
  fun p q => X (idx p) p * X (idx q) q *
    laplaceFixed (fun i j => quantize (c * W i j)) (idx p) (idx q)

theorem valid_sparseEnergy {c : QI} {r : ℝ} {W : Fin m → Fin m → QI}
    {w : Fin m → Fin m → ℝ} {X : Fin m → ι → Ball} {x : Fin m → ι → ℝ}
    (hc : c.Holds r) (hw : ∀ i j, j < i → (W i j).Holds (w i j))
    (hx : ∀ j, RowValid (X j) (x j)) (hr : Routed idx x) :
    Valid (sparseEnergy idx c W X) (r • energyMatrix w x) := by
  have he : r • energyMatrix w x = energyMatrix (fun i j => r * w i j) x := by
    simp only [energyMatrix, Finset.smul_sum, smul_smul]
  rw [he]
  intro p q
  rw [routed_energy _ hr]
  exact ((hx _ p).mul (hx _ q)).mul
    (valid_laplace (fun i j h => quantize_holds (hc.mul (hw i j h))) _ _)

end Erdos1045.SecantMatrix.Fixed.Direct
