module

public import Diameter.Defs
public import Diameter.EvenTrialEnergy
public import Diameter.EvenTrialPower
public import Diameter.TailKernel
import Diameter.BuildAfterConeCapRough

/-!
# First and third Fourier coefficients of the balanced edge field
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Spectral

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool}

def radial (s : Fin (2 * m) → Bool) : ZMod (2 * m) → ℝ := Box.cyclic (Box.field s)

theorem radial_V (hs : Word.Anti s) : V (radial s) = Box.score s :=
  (Box.V_eq_spectral (Box.field_half hs)).symm

theorem radial_shift (hs : Word.Anti s) (i : ZMod (2 * m)) :
    radial s (i + (m : ZMod (2 * m))) = -radial s i := by
  have ht : ZMod.finEquiv (2 * m) (Word.half m) = (m : ZMod (2 * m)) := by
    rw [Box.toZ, Word.val_half]
  unfold radial Box.cyclic
  rw [← ht, map_add, RingEquiv.symm_apply_apply, Box.field_half hs]

theorem radial_abs (s : Fin (2 * m) → Bool) (i : ZMod (2 * m)) :
    |radial s i| ≤ Box.amplitude (2 * m) := by
  have hm := NeZero.pos m
  have hA := (Box.amplitude_pos (show 2 ≤ 2 * m by omega)).le
  unfold radial Box.cyclic
  rcases Box.field_sign s ((ZMod.finEquiv (2 * m)).symm i) with h | h <;>
    simp only [h, abs_neg, abs_of_nonneg hA, le_refl]

theorem radial_first (hn : 128 ≤ 2 * m) (hs : Word.Balanced s) :
    ‖hat (fun i => (radial s i : ℂ)) 1‖ ≤ 6 * ((2 * m : ℕ) : ℝ)⁻¹ := by
  change ‖hat (Tail.realList (Tail.grid (Box.field s))) 1‖ ≤ _
  rw [← Tail.first_eq_hat, Tail.first_field]
  exact Tail.balanced_mode (by omega : 3 ≤ m) (by positivity)
    (Box.amplitude_pos (by omega)).le (amplitude_bounds hn).2
    Tail.norm_phase Tail.phase_add (Tail.phase_shift_re (by omega)) hs

theorem radial_transverse (hn : 128 ≤ 2 * m) (hs : Word.Balanced s) (i : ZMod (2 * m)) :
    |transverse (radial s) i| ≤ 0.1 := by
  have ht := (transverse_le (radial s) i).trans
    (mul_le_mul_of_nonneg_left (radial_first hn hs) (by norm_num))
  have hN : (128 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hn
  refine ht.trans ?_
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by linarith only [hN])]
  linarith only [hN]

theorem radial_three (hn : 128 ≤ 2 * m) (hs : Word.Balanced s) :
    0.98 ≤ ‖hat (fun i => (radial s i : ℂ)) 3‖ ^ 2 := by
  have hp : Box.power (Box.field s) 3 = Box.power (Box.field (Word.canonical m)) 3 := by
    obtain ⟨t, ht⟩ := hs.to_canonical
    rw [← Box.power_shift (Box.field s) t 3]
    have he : (fun i => Box.field s (i + t)) = Box.field (Word.canonical m) := by
      funext i
      rw [Box.field, Box.field, ht]
    rw [he]
  have h := (power_three hn).trans_eq hp.symm
  rw [Box.power_eq_coeff, Box.coeff, Nat.cast_ofNat] at h
  exact h

/-- Complete a balanced word to a center with small chords and the prescribed signed energy. -/
theorem balanced_center (hn : 128 ≤ 2 * m) (hs : Word.Balanced s) :
    ∃ C : ZMod (2 * m) → ℂ, (∀ i, C (i + (m : ZMod (2 * m))) = C i) ∧ EdgeBound C ∧
      imagEnergy C - realEnergy C = Box.score s ∧ energy C ≤ 0.52 := by
  have hq := radial_shift hs.anti
  obtain ⟨C, hper, hc, he⟩ := exists_center rfl (by omega : 3 ≤ 2 * m) (radial s) hq
  have h := center_bounds rfl hn hq (radial_abs s) (radial_transverse hn hs)
    (radial_three hn hs) hc he
  rw [radial_V hs.anti] at h
  exact ⟨C, hper, h⟩

end Erdos1045.EvenTrial
