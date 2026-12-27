module

public import Diameter.Defs
public import Diameter.SecantHarmonic
public import Diameter.FourierEdge
import Diameter.BuildAfterStationaryAuto

/-!
# From angle bounds to a quadratic correction

The reference sine energy is measured in the same half-grid as the trial.
The zero reference and a nonconstant stationary reference are both allowed.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open Finset Real

variable {m : ℕ} [NeZero m]

theorem grid_norm_sub {i j : Fin m} (hij : j < i) :
    ‖grid i - grid j‖ = 2 * Spectral.sine m (i.val - j.val) := by
  have hk : 0 < i.val - j.val := Nat.sub_pos_of_lt hij
  have ht : i.val - j.val < m := (Nat.sub_le _ _).trans_lt i.isLt
  have hs := Spectral.sine_pos hk ht
  have hj' : j.val ≤ i.val := hij.le
  have he (a : Fin m) : (a.val : ZMod m) = ZMod.finEquiv m a := by
    rw [← finEquiv_val a, ZMod.natCast_zmod_val]
  have hi : ZMod.finEquiv m i = ((i.val - j.val : ℕ) : ZMod m) + ZMod.finEquiv m j := by
    rw [Nat.cast_sub hj', he, he, sub_add_cancel]
  unfold grid
  rw [hi, Spectral.w_add, ← sub_one_mul, Spectral.w_natCast_sub_one, norm_mul,
    Spectral.norm_w, mul_one, norm_mul, Spectral.norm_phase, mul_one, norm_mul,
    Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  norm_num

private theorem sine_complement {k : ℕ} (hk : k ≤ m) :
    Spectral.sine (2 * m) (m - k) = cos (π * k / (2 * m)) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  unfold Spectral.sine
  rw [Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat,
    show π * ((m : ℝ) - k) / (2 * m) = π / 2 - π * k / (2 * m) by field_simp,
    sin_pi_div_two_sub]

/-- The half-grid weight is exactly the coefficient obtained from the
four full-grid copies of a pair, with multiplier two. -/
theorem gridWeight_eq {i j : Fin m} (hij : j < i) :
    gridWeight i j =
      1 / Spectral.sine (2 * m) (i.val - j.val) ^ 2 +
      1 / Spectral.sine (2 * m) (m - (i.val - j.val)) ^ 2 := by
  rw [gridWeight, grid_norm_sub hij]
  have hk : 0 < i.val - j.val := Nat.sub_pos_of_lt hij
  have ht : i.val - j.val < m := (Nat.sub_le _ _).trans_lt i.isLt
  generalize i.val - j.val = k at *
  have hl := Spectral.sine_pos hk (show k < 2 * m by omega)
  have hr := Spectral.sine_pos (Nat.sub_pos_of_lt ht) (show m - k < 2 * m by omega)
  have he : Spectral.sine m k = 2 * Spectral.sine (2 * m) k * Spectral.sine (2 * m) (m - k) := by
    rw [sine_complement ht.le, Spectral.sine, Spectral.sine, Nat.cast_mul, Nat.cast_ofNat,
      ← sin_two_mul, show 2 * (π * k / (2 * m)) = π * k / m by ring]
  have hid : Spectral.sine (2 * m) k ^ 2 + Spectral.sine (2 * m) (m - k) ^ 2 = 1 := by
    rw [sine_complement ht.le, Spectral.sine, Nat.cast_mul, Nat.cast_ofNat, sin_sq_add_cos_sq]
  rw [he]
  field_simp
  linarith only [hid]

def energyError (m : ℕ) [NeZero m] (τ v : ℝ) : ℝ :=
  v * √(2 * harmonic m) / (2 * (m : ℝ) * cos τ ^ 3)

variable {τ δ a₀ ε C v : ℝ} {σ R T Q P θ θ₀ η η₀ : Fin m → ℝ}

/-- Matching and crossing angle data at two configurations, including
the auxiliary midpoint for a comparison based on a nonstationary trial. -/
structure Angles (τ δ a₀ : ℝ) (θ θ₀ η η₀ : Fin m → ℝ) : Prop where
  tau : τ < π / 2
  cap : slopeCap τ δ a₀ < π / 2
  ref : a₀ ≤ τ
  bound : ∀ i, |θ i| ≤ τ
  bound₀ : ∀ i, |θ₀ i| ≤ a₀
  left : ∀ i, |θ i - η i| ≤ δ
  right : ∀ i, |θ (i + 1) - η i| ≤ δ
  left₀ : ∀ i, |θ₀ i - η₀ i| ≤ a₀
  right₀ : ∀ i, |θ₀ (i + 1) - η₀ i| ≤ a₀

/-- The two constraints on the reference, restricted to one period. -/
structure Reference (v : ℝ) (θ₀ : Fin m → ℝ) : Prop where
  nonneg : 0 ≤ v
  energy_le : energy gridWeight (fun i ↦ sin (θ₀ i)) ≤ 2 * v ^ 2

theorem Reference.zero : Reference 0 (fun _ : Fin m ↦ 0) :=
  ⟨le_rfl, by simp [energy]⟩

theorem Angles.radial_sq (H : Angles τ δ a₀ θ θ₀ η η₀)
    (hR : ∀ i, R i = cos (θ₀ i) - cos (θ i))
    (hT : ∀ i, T i = sin (θ i) - sin (θ₀ i)) (i : Fin m) :
    R i ^ 2 ≤ tan ((τ + a₀) / 2) ^ 2 * T i ^ 2 := by
  have h := radial_bound H.tau (H.bound i) (H.bound₀ i) H.ref
  rw [hR, hT]
  have he := sq_le_sq.mpr (h.trans (le_abs_self _))
  rwa [mul_pow, sq_abs] at he

/-- The second matching constraint, with no point-evaluation hypothesis left. -/
theorem Angles.energy_le (H : Angles τ δ a₀ θ θ₀ η η₀) (Hv : Reference v θ₀)
    (hR : ∀ i, R i = cos (θ₀ i) - cos (θ i))
    (hT : ∀ i, T i = sin (θ i) - sin (θ₀ i)) (hmean : ∑ i, T i = 0) :
    energy gridWeight R ≤ (tan τ + energyError m τ v) ^ 2 * energy gridWeight T := by
  have ht0 := (abs_nonneg _).trans (H.bound 0)
  have hcos := cos_cap_pos H.tau ht0
  have hH := harmonic_nonneg m
  have hx := energy_nonneg gridWeight_nonneg T
  let u := √(harmonic m / (2 * (m : ℝ)) ^ 2 * energy gridWeight T)
  have hu : ∀ i, |sin (θ i) - sin (θ₀ i)| ≤ u := by
    intro i
    rw [← hT]
    exact Real.le_sqrt_of_sq_le (point_grid hmean i)
  have hd : 0 ≤ energyError m τ v := by
    have hv := Hv.nonneg
    unfold energyError
    positivity
  have hbd : (u / cos τ ^ 3) ^ 2 * energy gridWeight (fun i ↦ sin (θ₀ i)) ≤
      energyError m τ v ^ 2 * energy gridWeight T := by
    refine (mul_le_mul_of_nonneg_left Hv.energy_le (sq_nonneg _)).trans_eq ?_
    unfold u energyError
    rw [div_pow, Real.sq_sqrt (by positivity), div_pow, mul_pow v, Real.sq_sqrt (by positivity : 0 ≤ 2 * harmonic m)]
    ring
  rw [funext hR, funext hT]
  rw [funext hT] at hbd
  exact radial_energy gridWeight_nonneg H.tau ht0 hd H.bound
    (fun i ↦ (H.bound₀ i).trans H.ref) hu hbd

/-- The sector contribution used in the matrix test. -/
def sectorTerm (τ δ a₀ ε C v : ℝ) (σ R T Q P : Fin m → ℝ) : ℝ :=
  let n := 2 * (m : ℝ)
  let χ := tan (slopeCap τ δ a₀)
  correction n (tan ((τ + a₀) / 2)) (tan τ + energyError m τ v) χ
    (crossingCoeff n ε C δ a₀ χ) gridWeight σ R T Q P

theorem Angles.sector_nonneg (H : Angles τ δ a₀ θ θ₀ η η₀) (Hv : Reference v θ₀)
    (hε : 0 < ε) (hC : 0 ≤ C) (hs : ∀ i, σ i ^ 2 = 1)
    (hR : ∀ i, R i = cos (θ₀ i) - cos (θ i))
    (hT : ∀ i, T i = sin (θ i) - sin (θ₀ i)) (hmean : ∑ i, T i = 0)
    (hproj : ∀ i, Projection (2 * m) ε C (σ i) (R i) (R (i + 1)) (T i) (T (i + 1))
      (Q i) (P i) (η i) (η₀ i)) :
    0 ≤ sectorTerm τ δ a₀ ε C v σ R T Q P := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hn : 0 < 2 * (m : ℝ) := by positivity
  apply correction_nonneg hn (H.radial_sq hR hT) (H.energy_le Hv hR hT hmean)
  intro i
  exact (hproj i).sq hn hε hC (hs i) H.cap
    (H.bound i) (H.bound _) (H.bound₀ i) (H.bound₀ _)
    (H.left i) (H.right i) (H.left₀ i) (H.right₀ i)
    (hR i) (hR _) (hT i) (hT _)

end Erdos1045.Secant
