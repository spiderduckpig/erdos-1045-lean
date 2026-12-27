module

public import Diameter.SaturationMotions
public import Diameter.SaturationHinges
public import Diameter.ConvexGreenBound
import Diameter.BuildAfterWordOrder

@[expose] public section

noncomputable section

open Finset

namespace Erdos1045.Saturation

variable {n : ℕ} {z : Fin n → ℂ} {μ : Fin n → Fin n → ℝ}

/-- With the diameter normalized to two, the force coefficient is a quarter
of the multiplier for log distance. -/
def force (μ : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ := μ i j / 4

theorem force_symm (h : Equilibrium z μ) (i j : Fin n) : force μ i j = force μ j i := by
  rw [force, force, h.symm i j]

theorem force_eq (h : Equilibrium z μ) (i j : Fin n) :
    force μ i j = μ i j * inverseSquare z i j := by
  by_cases he : ‖z i - z j‖ = 2
  · rw [force, inverseSquare, he]
    ring
  · rw [force, h.support _ _ he, zero_mul, zero_div]

theorem load_project (h : Equilibrium z μ) (i : Fin n) (D : ℂ) (y e : Fin n → ℝ)
    (hy : ∀ j, inverseSquare z i j * (y i - y j) =
      (D / (z i - z j)).re - e j) :
    voltageLoad (inverseSquare z) y i - voltageLoad (force μ) y i =
      ∑ j, (μ i j - 1) * e j := by
  have hc (j : Fin n) :
      force μ i j * (y i - y j) = μ i j * ((D / (z i - z j)).re - e j) := by
    rw [force_eq h, mul_assoc, hy]
  simp only [voltageLoad, hc, hy, mul_sub, sub_mul, one_mul, sum_sub_distrib]
  linarith only [h.project i D]

/-- The affine heights on the sites are in the kernel of the stress. -/
theorem load_plane (h : Equilibrium z μ) {y : Fin n → ℝ} (hy : Plane z y) (i : Fin n) :
    voltageLoad (inverseSquare z) y i = voltageLoad (force μ) y i := by
  obtain ⟨a,b,c,hy⟩ := hy
  have he (j : Fin n) : inverseSquare z i j * (y i - y j) =
      ((⟨b,c⟩ : ℂ) / (z i - z j)).re - 0 := by
    rw [hy, hy, inverseSquare, Complex.div_re, Complex.normSq_eq_norm_sq]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  simpa only [mul_zero, sum_const_zero, sub_eq_zero] using
    load_project h i ⟨b,c⟩ y (fun _ => 0) he

/-- The load on squared radii is the excess of the multiplier row sums. -/
theorem load_radii (hi : Function.Injective z) (h : Equilibrium z μ) (i : Fin n) :
    voltageLoad (inverseSquare z) (radii z) i - voltageLoad (force μ) (radii z) i =
      (∑ j, μ i j) - ((n : ℝ) - 1) := by
  let e := fun j => if i = j then (0 : ℝ) else 1
  have he (j : Fin n) : inverseSquare z i j * (radii z i - radii z j) =
      (2 * z i / (z i - z j)).re - e j := by
    by_cases hij : i = j
    · subst j; simp [e]
    have hn := Complex.normSq_pos.mpr (sub_ne_zero.mpr (hi.ne hij))
    simp only [e, ite_eq_right hij, inverseSquare, radii, Complex.sq_norm, Complex.div_re]
    field_simp
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [load_project h i (2*z i) (radii z) e he, ← signed_row μ i]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j; simp [e, signed, h.diag]
  · simp [e, signed, hij]

/-- The scalar trace defect equals the stress evaluated on squared radii. -/
theorem defect_eq (hi : Function.Injective z) (h : Equilibrium z μ) :
    defect z μ = (∑ i, radii z i * voltageLoad (inverseSquare z) (radii z) i) -
      ∑ i, radii z i * voltageLoad (force μ) (radii z) i := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub, load_radii hi h, mul_comm]

theorem constant_of_load_zero [NeZero n] (hi : Function.Injective z) {y : Fin n → ℝ}
    (hh : ∀ i, voltageLoad (inverseSquare z) y i = 0) :
    ∃ t : ℝ, ∀ i, y i = t := by
  obtain ⟨i,_,hm⟩ := exists_max_image univ y univ_nonempty
  refine ⟨y i,fun j => ?_⟩
  by_cases he : i = j
  · rw [he]
  have hn (k : Fin n) (_ : k ∈ univ) :
      0 ≤ inverseSquare z i k * (y i - y k) :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sub_nonneg.mpr (hm _ (mem_univ _)))
  have hz := (sum_eq_zero_iff_of_nonneg hn).mp (hh i) j (mem_univ _)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (inverseSquare_pos hi he).ne')).symm

end Erdos1045.Saturation
