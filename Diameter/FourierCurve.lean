module

public import Diameter.FourierBend
public import Diameter.FourierSpinList
public import Diameter.TailLine
import Diameter.BuildGroup0366

/-!
# The angular curvature and chord norms on the localized chart
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Tail (angular poly grid)
open Frozen (aS sizeSq)
open Finset

theorem angular_curve {m : ℕ} [NeZero m] (hn : 128 ≤ 2*m)
    (θ η : Fin (2*m) → ℝ) (x : ℝ)
    (hθ : ∀ i, θ (i + Word.half m) = θ i) (hη : ∀ i, η (i + Word.half m) = η i)
    (hmθ : ∑ i, θ i = 0) (hmη : ∑ i, η i = 0)
    (hs : aS (θ + x • η) ≤ 8 / ((2*m : ℕ) : ℝ)) (hu : aS η ≤ 1) :
    let A := fun t : ℝ ↦ angular (θ + t • η)
    deriv (deriv (fun t ↦ poly (A t))) x ≤ -2 * aS η ^ 2 + 0.04 ∧
    sizeSq (A x) ≤ 0.063^2 ∧
    (∀ i, ‖A x i‖ ≤ 0.0422) ∧
    sizeSq (deriv A x) ≤ 1.52 * aS η ^ 2 ∧
    sizeSq (deriv (deriv A) x) ≤ 0.1^2 := by
  have hp : ∀ i, (θ + x • η) (i + Word.half m) = (θ + x • η) i := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, hθ, hη]
  have hz : ∑ i, (θ + x • η) i = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
      ← Finset.mul_sum, hmθ, hmη, mul_zero, add_zero]
  have h := spinBounds_of_zero hn hp hz
  have k := spinBounds_of_zero hn hη hmη
  have ht : aS (θ + x • η) ≤ 0.0625 := by
    have hn' : (128:ℝ) ≤ ((2*m : ℕ) : ℝ) := by exact_mod_cast hn
    exact hs.trans ((div_le_iff₀ (by linarith only [hn'])).mpr (by linarith only [hn']))
  dsimp only
  refine ⟨?_,h.angle_size ht,list_angle_peak hn hp h ht,?_,?_⟩
  · rw [angular_poly]
    exact h.bend k ht hu
  · rw [deriv_angular]
    refine (h.speed k ht).trans ?_
    linarith only [sq_nonneg (aS η)]
  · rw [deriv_angular₂]
    exact h.accel_bound k ht hu

theorem angular_curve_of_half {n m : ℕ} [NeZero n] (hm : n = 2*m) (hn : 128 ≤ n)
    (θ η : Fin n → ℝ) (x : ℝ) (hθ : Tail.Half θ m) (hη : Tail.Half η m)
    (hmθ : ∑ i, θ i = 0) (hmη : ∑ i, η i = 0)
    (hs : aS (θ + x • η) ≤ 8 / (n:ℝ)) (hu : aS η ≤ 1) :
    let A := fun t : ℝ ↦ angular (θ + t • η)
    deriv (deriv (fun t ↦ poly (A t))) x ≤ -2 * aS η ^ 2 + 0.04 ∧
    sizeSq (A x) ≤ 0.063^2 ∧
    (∀ i, ‖A x i‖ ≤ 0.0422) ∧
    sizeSq (deriv A x) ≤ 1.52 * aS η ^ 2 ∧
    sizeSq (deriv (deriv A) x) ≤ 0.1^2 := by
  subst n
  have : NeZero m := ⟨by omega⟩
  exact angular_curve hn θ η x (Tail.half_word_iff.mp hθ) (Tail.half_word_iff.mp hη)
    hmθ hmη hs hu

end Erdos1045.Spectral
