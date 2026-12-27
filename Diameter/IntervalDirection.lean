module

public import Diameter.Defs
public import Diameter.IntervalSupport
public import Diameter.IntervalEndpoints
public import Diameter.OddScale
import Diameter.BuildAfterMatrixJointCheck

@[expose] public section

noncomputable section

namespace Erdos1045.GridAngle

open Real Cone Secant Finset
open scoped ComplexConjugate Fin.NatCast

variable {n k : ℕ} [NeZero n]

/-- Write the chord test with the first endpoint at zero. -/
def basis (n k : ℕ) [NeZero n] : ℂ :=
  (regular n 1 - 1) / (regular n (k : Fin n) - 1)

def flip (v : Bool) (x : ℂ) : ℂ := if v then conj x else x

def priceCoeff (k : ℕ) (b : ℝ) (v : Bool) (j : Fin n) : ℂ :=
  turn b * ((((if j.val < k then (1 : ℂ) else 0) - k / (n : ℂ)) *
    (flip v (basis n k) * flip v (regular n j))) - 1 / (n : ℂ))

theorem mem_arc_shift (hk : k ≤ n) (i j : Fin n) : i+j ∈ arc i k ↔ j.val < k := by
  rw [arc, mem_image]
  constructor
  · rintro ⟨l, hl, he⟩
    have h := mem_range.mp hl
    have hv := congrArg Fin.val (add_left_cancel he : (l : Fin n) = j)
    rwa [← hv, Fin.val_cast_of_lt (h.trans_le hk)]
  · intro hj
    exact ⟨j.val, mem_range.mpr hj, by rw [Fin.cast_val_eq_self]⟩

theorem relative_displacement (k : ℕ) (i j : Fin n) :
    displacement (regular n) 1 (i+j) / displacement (regular n) k i =
    basis n k * regular n j := by
  have hp : regular n i ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_regular]; norm_num)
  rw [displacement, displacement, Nat.cast_one, regular_add, regular_add, regular_add i,
    ← mul_sub_one, ← mul_sub_one, mul_assoc, mul_div_mul_left _ _ hp, basis]
  ring

theorem direction_shift (hk : k ≤ n) (i j : Fin n) (b : ℝ) (v : Bool) :
    direction (fun t ↦ flip v (regular n t)) k i 1 1 (turn b) (i+j) =
      priceCoeff k b v j := by
  have hf (l : ℕ) (t : Fin n) :
      displacement (fun r ↦ flip v (regular n r)) l t =
        flip v (displacement (regular n) l t) := by
    cases v <;> simp [flip, displacement]
  have hh (x y : ℂ) : flip v x / flip v y = flip v (x / y) := by
    cases v <;> simp [flip]
  have hm (x y : ℂ) : flip v (x * y) = flip v x * flip v y := by
    cases v <;> simp [flip]
  simp only [direction, Complex.ofReal_one, one_mul, mem_arc_shift hk, hf, hh,
    relative_displacement, hm, priceCoeff]

def energy (n : ℕ) (D : ℚ) : ℝ :=
  ((n : ℝ)^2 * ((cos (π / (2*n)))⁻¹ - 1) + D) / n

def correlation (n : ℕ) (D : ℚ) : ℝ := 1 - (D : ℝ) / (n : ℝ)^2

theorem normalized_angle {D U : ℚ} {z : Fin n → ℂ} (hn : 2 ≤ n) (ho : BoundaryOrder z)
    (hg : Word.Gauge z) (hz : Optimal z)
    (hd : alignment z (regular n) ≤ (D : ℝ))
    (he : Perimeter.V z 1 1 ≤ (U : ℝ))
    (hk : k ≤ n) {b α : ℝ} (hb : 0 ≤ b) (hB : b ≤ π)
    (ht : ∀ v, Support (n := n) (priceCoeff k b v)
      α (energy n D) U (correlation n D) b) (i : Fin n) :
    |(ratio z k i).arg| ≤ b := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs := OddCase.sideRadius_le hn ho hz.1
  have ha : edgeAngle z / (n : ℝ) ≤ energy n D := by
    rw [edge_eq hn, energy]
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub hs (le_refl 1)) (sq_nonneg _)) hd)
      hn'.le
  have hr : correlation n D ≤ ‖Spectral.hat (z ∘ (ZMod.finEquiv n).symm) 1‖ := by
    change deficit z ≤ _ at hd
    rw [deficit_eq_hat hg] at hd
    rw [correlation, sub_le_comm, le_div_iff₀ (sq_pos_of_pos hn'), mul_comm]
    exact hd
  have hu (v : Bool) :
      Support (direction (fun t ↦ flip v (regular n t)) k i 1 1 (turn b))
        α (energy n D) U (correlation n D) b :=
    (ht v).reindex (Equiv.addLeft i) (fun j ↦ direction_shift hk i j b v)
  exact support_angle (control hn hz.injective hg) hk ha he hr hb
    (sin_nonneg_of_nonneg_of_le_pi hb hB) (hu false) (hu true)

end Erdos1045.GridAngle
