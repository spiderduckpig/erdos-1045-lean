module

public import Diameter.FourierCone
public import Diameter.ProjectionConeJ

/-!
# Removing the first chord layer

Pair the opposite offsets before applying the spectral identities for sums
over all chords. The edge is then subtracted explicitly.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Finset Perimeter OddCase
open scoped ComplexConjugate

variable {n k h : ℕ} [NeZero n]

theorem norm_reverse (z : ZMod n → ℂ) (a l : ZMod n) (F : ℂ → ℝ) :
    ‖hat (fun i ↦ (F (chord z (-a) i) : ℂ)) l‖ =
      ‖hat (fun i ↦ (F (chord z a i) : ℂ)) l‖ := by
  have ht := congrArg norm (hat_translate (fun i ↦ (F (chord z (-a) i) : ℂ)) a l)
  simp only [chord_reverse, norm_mul, norm_w, one_mul] at ht
  exact ht.symm

theorem modeX_layers (z : ZMod n → ℂ) (l : ZMod n) :
    modeX z l = (n : ℝ) * ∑ k ∈ layers n, weight n k * ‖reHat (chord z (k : ZMod n)) l‖^2 := by
  rw [modeX, sum_erase_cyclic_layers _ (fun a ↦ by
    simp only [reHat, norm_reverse z a l Complex.re])]
  ring

theorem modeI_layers (z : ZMod n → ℂ) (l : ZMod n) :
    modeI z l = (n : ℝ) * ∑ k ∈ layers n, weight n k * ‖imHat (chord z (k : ZMod n)) l‖^2 := by
  rw [modeI, sum_erase_cyclic_layers _ (fun a ↦ by
    simp only [imHat, norm_reverse z a l Complex.im])]
  ring

def rowX (z : Fin n → ℂ) (h k : ℕ) := cov z h (layerA n h k) (layerB n h k)
def rowI (z : Fin n → ℂ) (h k : ℕ) := cov z h (layerB n h k) (layerA n h k)

theorem rows_eq (hn : 4 ≤ n) (z : Fin n → ℂ) (hh : h ∈ layers n) (hk : k ∈ layers n) :
    rowX z h k = (n : ℝ)^2 * weight n h * ‖reHat (chord (cyclic z) (k : ZMod n)) h‖^2 ∧
    rowI z h k = (n : ℝ)^2 * weight n h * ‖imHat (chord (cyclic z) (k : ZMod n)) h‖^2 := by
  obtain ⟨hk₀,hk₁⟩ := mem_layers.mp hk
  obtain ⟨hh₀,hh₁⟩ := mem_layers.mp hh
  have hv := ZMod.val_natCast_of_lt (by omega : h < n)
  have hs := layer_covariance (cyclic z) hk₀ (by omega) (l := (h : ZMod n))
    (by rw [hv]; omega) (by rw [hv]; omega)
  rw [hv] at hs
  rw [hs.1,hs.2]
  exact ⟨rfl,rfl⟩

theorem row_one (hn : 4 ≤ n) (z : Fin n → ℂ) (hh : h ∈ layers n) :
    rowX z h 1 = covX z h ∧ rowI z h 1 = covY z h := by
  have he := rows_eq hn z hh (mem_layers.mpr ⟨by omega, by omega⟩ : 1 ∈ layers n)
  rw [Nat.cast_one] at he
  exact he

theorem sum_rowX (hn : 4 ≤ n) (z : Fin n → ℂ) (hh : h ∈ layers n) :
    ∑ k ∈ layers n, weight n k * rowX z h k =
      n * weight n h * modeX (cyclic z) (h : ZMod n) := by
  rw [modeX_layers, ← mul_assoc, Finset.mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [(rows_eq hn z hh hk).1]
  ring

theorem sum_rowI (hn : 4 ≤ n) (z : Fin n → ℂ) (hh : h ∈ layers n) :
    ∑ k ∈ layers n, weight n k * rowI z h k =
      n * weight n h * modeI (cyclic z) (h : ZMod n) := by
  rw [modeI_layers, ← mul_assoc, Finset.mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [(rows_eq hn z hh hk).2]
  ring

/-- Contribution of one frequency to the non-edge projection budget. -/
def coneRow (z : Fin n → ℂ) (h : ℕ) : ℝ := 2 / (n : ℝ) *
  ∑ k ∈ (layers n).erase 1, weight n k * (1.145 * rowI z h k - 0.455 * rowX z h k)

theorem coneRow_eq (hn : 4 ≤ n) (z : Fin n → ℂ) (hh : h ∈ layers n) :
    coneRow z h = 2 * weight n h *
      (1.145 * modeI (cyclic z) h - 0.455 * modeX (cyclic z) h) -
        2/(n : ℝ) * (1.145 * covY z h - 0.455 * covX z h) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  rw [coneRow, Cone.erase_first (by omega : 3 ≤ n) (fun k ↦
    1.145 * rowI z h k - 0.455 * rowX z h k), (row_one hn z hh).1, (row_one hn z hh).2]
  simp only [mul_sub (weight n _), sum_sub_distrib,
    mul_left_comm (weight n _) (1.145:ℝ), mul_left_comm (weight n _) (0.455:ℝ),
    ← Finset.mul_sum, sum_rowX hn z hh, sum_rowI hn z hh]
  field_simp

theorem projectionCost_le_rows (hn : 4 ≤ n) {z : Fin n → ℂ} (hg : Word.Gauge z) :
    Cone.projectionCost z ≤ ∑ h ∈ layers n, coneRow z h := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  unfold Cone.projectionCost coneRow
  rw [← Finset.mul_sum, sum_comm, Finset.mul_sum]
  apply sum_le_sum
  intro k hk
  have hk' := (mem_erase.mp hk).2
  rw [← Finset.mul_sum, mul_left_comm, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ _).le
  have hx : (∑ h ∈ layers n, rowX z h k) ≤ (n : ℝ)/2 * Cone.realPart z k := by
    rw [layer_real hn z hk']
    exact le_add_of_nonneg_left (by positivity)
  have hy : (n : ℝ)/2 * Cone.imagPart z k = ∑ h ∈ layers n, rowI z h k :=
    layer_imag hn hg hk'
  rw [div_mul_eq_mul_div, le_div_iff₀ hn']
  linarith only [hx,hy]

end Erdos1045.Spectral
