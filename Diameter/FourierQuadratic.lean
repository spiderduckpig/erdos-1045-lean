module

public import Diameter.FourierOpposite
public import Diameter.ProjectionConeQuad

/-!
# The non-edge cost as a quadratic form on the edge field

The sum of the real and imaginary mode energies diagonalizes in the complex
coefficients of the opposite frequencies. Their difference diagonalizes in
the real and imaginary parts. Combining both identities avoids summing the
three entries of each layer matrix separately.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Finset Perimeter OddCase Projection
open scoped ComplexConjugate

variable {n h : ℕ} [NeZero n]

theorem cov_plus (z : Fin n → ℂ) (h : ℕ) :
    (n : ℝ)^2 * weight n h * ‖hat (chord (cyclic z) 1) h‖^2 =
      covX z h + 2 * covZ z h + covY z h := by
  have ha := cov_eq z h 1 1
  rw [cov, covariance_eq, Complex.ofReal_one, one_mul, one_mul, ← hat_re_add_im] at ha
  simpa using ha

theorem cov_minus (z : Fin n → ℂ) (h : ℕ) :
    (n : ℝ)^2 * weight n h * ‖hat (chord (cyclic z) 1) (-(h : ZMod n))‖^2 =
      covX z h - 2 * covZ z h + covY z h := by
  have ha := cov_eq z h 1 (-1)
  rw [cov, covariance_eq, Complex.ofReal_neg, Complex.ofReal_one, one_mul, neg_one_mul,
    ← sub_eq_add_neg, ← conj_hat_neg, RCLike.norm_conj] at ha
  rw [ha]
  ring

theorem modes_plus (z : Fin n → ℂ) (hl : 2 ≤ h) (hu : h+2 ≤ n) :
    weight n h * (modeX (cyclic z) h + modeI (cyclic z) h) =
      (b n (h+1) * (covX z h + 2 * covZ z h + covY z h) +
        b n (n-h+1) * (covX z h - 2 * covZ z h + covY z h)) / 4 := by
  have hv := ZMod.val_natCast_of_lt (by omega : h < n)
  have hv' : (-(h : ZMod n)).val = n-h := by
    rw [neg_val (cast_ne_zero_of_pos_lt (by omega) (by omega)), hv]
  rw [modeX_add_modeI, modeMass_eq_edge (cyclic z) (by omega : (h : ZMod n).val + 1 < n),
    modeMass_eq_edge (cyclic z) (by omega : (-(h : ZMod n)).val + 1 < n), hv', hv,
    ← cov_plus, ← cov_minus]
  ring

theorem modes_minus (z : Fin n → ℂ) (hl : 0 < h) (hu : h < n) :
    weight n h * (modeI (cyclic z) h - modeX (cyclic z) h) =
      g n h / 2 * (covY z h - covX z h) := by
  rw [modeI_sub_modeX _ (cast_ne_zero_of_pos_lt hl hu), ZMod.val_natCast_of_lt hu,
    covY, covX, edgeY, edgeX]
  ring

theorem coneRow_quad (hn : 4 ≤ n) (z : Fin n → ℂ) (hl : 2 ≤ h) (hu : h ≤ n/2) :
    coneRow z h = coneQuad n h (covX z h) (covY z h) (covZ z h) := by
  have hh : h ∈ layers n := mem_layers.mpr ⟨by omega, hu⟩
  rw [coneRow_eq hn z hh, coneQuad]
  linarith only [modes_plus z hl (by omega), modes_minus z (by omega : 0 < h) (by omega)]

theorem coneRow_high (hn : 128 ≤ n) (z : Fin n → ℂ) (hl : 3 ≤ h) (hu : h ≤ n/2) :
    coneRow z h ≤ coneJ n h * covY z h := by
  rw [coneRow_quad (by omega) z (by omega) hu]
  exact coneQuad_le hn hl hu (covX_nonneg _ _) (covY_nonneg _ _) (covZ_sq_le _ _)

theorem coneRow_first (hn : 128 ≤ n) (z : Fin n → ℂ) :
    coneRow z 1 ≤ coneJ n 1 * covY z 1 := by
  have j : coneJ n 1 = 0.345 := by
    simp [coneJ, min_eq_left (by omega : 1 ≤ n-1)]
  have hm : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have hw : weight n 1 = 1 := ite_eq_right (by omega)
  have hh := modes_minus z (by decide : 0 < 1) (by omega)
  rw [g_one, zero_div, zero_mul, hw, one_mul, Nat.cast_one] at hh
  have hsub : 0 ≤ 2/(n : ℝ) * (1.145 * covY z 1 - 0.455 * covX z 1) := by
    apply mul_nonneg (by positivity)
    rw [(cov_one (by omega) z).1]
    linarith only [covY_nonneg z 1]
  rw [coneRow_eq (by omega) z hm, j]
  refine (sub_le_self _ hsub).trans ?_
  rw [covY, edgeY, hw, Nat.cast_one]
  linarith only [hh, modeI_first (cyclic z) (by omega)]

end Erdos1045.Spectral
