module

public import Diameter.TailComplete
public import Diameter.TailCross
import Diameter.BuildAfterBoxChartDeriv

/-!
# The reference model and its mixed term for a general center displacement

Polarization with a reference carrying only the first transverse modes
preserves the transverse penalty. Only the radial interaction remains.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Finset Tail Spectral

variable {n m : ℕ} [NeZero n]

private theorem polarized_chords (X U : ZMod n → ℂ) :
    (∑ p : Pair n, -((ratios X p) ^ 2).re) -
      2 * (∑ p : Pair n, (ratios X p * ratios U p).re) =
    (imagEnergy (X+U) - realEnergy (X+U)) - (imagEnergy U - realEnergy U) := by
  rw [← signed_ratios, ← signed_ratios, Finset.mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  have hh : ratios (X+U) p = ratios X p + ratios U p := chord_add _ _ _ _
  rw [hh, add_sq, Complex.add_re, Complex.add_re, mul_assoc, two_mul (ratios X p * ratios U p), Complex.add_re]
  ring

private theorem invariant_penalty (hm : n = 2*m) (hn : 3 ≤ n)
    {f : Fin n → ℝ} (ha : AntiField f m) (U : ZMod n → ℂ) :
    V (edgeReal (complete n f + U)) = V (edgeReal U) := by
  refine V_congr _ _ fun l hl hu ↦ ?_
  have he : realList (edgeReal (complete n f + U)) =
      fun i ↦ realList (grid (J n f)) i + realList (edgeReal U) i := by
    rw [← complete_real hm hn ha]
    funext i
    change ((edgeReal (fun j ↦ complete n f j + U j) i : ℝ) : ℂ) = _
    simp only [realList, edgeReal, chord_add, Complex.add_re, mul_add, Complex.ofReal_add]
  change hat (realList (edgeReal (complete n f + U))) l = hat (realList (edgeReal U)) l
  rw [he, hat_add, J_interior f l hl hu, zero_add]

theorem model_cross (hn : 6 ≤ n) (hm : n = 2*m)
    {f : Fin n → ℝ} (ha : Tail.AntiField f m)
    {U : ZMod n → ℂ} (hu : ∀ i, U (i+m) = U i) :
    let X := Tail.complete n f
    (∑ p : Tail.Pair n, -((Tail.ratios X p) ^ 2).re) -
      2 * (∑ p : Tail.Pair n, (Tail.ratios X p * Tail.ratios U p).re) =
    Box.V f + Tail.mean (fun i ↦ Box.T f i * Tail.radial U i) := by
  have hn₃ : 3 ≤ n := by omega
  have hX := (completion hm hn₃ ha).1
  have ht : ∀ i, (complete n f + U) (i + m) = (complete n f + U) i :=
    fun i ↦ by simp only [Pi.add_apply, hX, hu]
  have hr : radial (complete n f + U) = f + radial U := by
    conv_rhs => rw [← complete_radial hm hn₃ ha]
    funext i
    simp only [radial, Pi.add_apply, edgeImag]
    rw [show chord (complete n f + U) 1 (ZMod.finEquiv n i) =
      chord (complete n f) 1 (ZMod.finEquiv n i) + chord U 1 (ZMod.finEquiv n i) from
      chord_add _ _ _ _, Complex.add_im]
    ring
  dsimp only
  rw [polarized_chords, edge_signed hm ht, edge_signed hm hu, ← radial_value hm ht,
    ← radial_value hm hu, invariant_penalty hm hn₃ ha, hr,
    show (fun i ↦ Box.T f i * radial U i) = (fun i ↦ radial U i * Box.T f i) from
      funext fun _ ↦ mul_comm _ _, mean_T]
  unfold Box.V
  rw [(Box.matrix_symmetric n).energy_add]
  ring

end Erdos1045.Filters
