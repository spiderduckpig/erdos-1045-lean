module

public import Diameter.FourierFilterFrame
import Diameter.BuildAfterBoxSupportStarred

/-!
# The sector estimate summed about a prescribed reference
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Finset Tail Spectral
open Frozen (sizeSq realSq imagSq fourth mixed)

theorem filter_log_fourth {n m : ℕ} [NeZero n] (hn : 6 ≤ n) (hm : n = 2*m)
    {f : Fin n → ℝ} (ha : Tail.AntiField f m)
    {U : ZMod n → ℂ} (hu : ∀ i, U (i+m) = U i)
    {θ : ZMod n → ℝ} (hp : ∀ i, θ (i+m) = θ i)
    {z : ZMod n → ℂ} (hz : ∀ i, z i = Spectral.w i + Spectral.angleField θ i +
      (Tail.complete n f i + U i))
    {b R x d h L K c l k : ℝ} (pd : DiskPrice b R x d h L K c l k)
    (hf : ∀ p : Tail.Pair n, ‖Tail.ratios (Tail.complete n f) p‖ ≤ x)
    (hc : ∀ p : Tail.Pair n, Tail.ratios z p ≠ 0 ∧
      ‖Tail.ratios z p‖ ≤ R ∧ |(Tail.ratios z p).arg| ≤ b)
    {F D E : ℝ} (hF : 0 ≤ F) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hfourth : Frozen.fourth (Tail.ratios (Tail.complete n f)) ≤ F^2)
    (hangle : Spectral.energy (Spectral.angleField θ) ≤ D^2)
    (hcenter : Spectral.energy U ≤ E^2) :
    (∑ p : Tail.Pair n, 2 * Real.log ‖Tail.ratios z p‖) ≤
      Box.V f + Tail.mean (fun i ↦ Box.T f i * Tail.radial U i) +
      F^2/2 + 2/(1-x^2) * (F*D + x*(F*E)) +
      ((∑ a, ∑ i, (Spectral.chord (Spectral.angleField θ) a i).re) +
        k * Spectral.imagEnergy (Spectral.angleField θ) - l * Spectral.realEnergy (Spectral.angleField θ)) +
      (k * Spectral.imagEnergy U - l * Spectral.realEnergy U) := by
  have hx := (completion hm (by omega) ha).1
  let P := refFrame hm hp hx hu
  have he (p : Pair n) : 1 + P.X p + (P.Z p + P.U p) = ratios z p := by
    rw [funext hz]
    exact ref_sum hm hp hx hu p
  have hP : Fits P b R x := by
    intro p
    rw [he]
    exact ⟨hf p, hc p⟩
  have hobj : P.objective = ∑ p, 2 * Real.log ‖ratios z p‖ := by
    simp only [Frozen.Frame.objective, Frozen.Frame.logTerm, he]
  have hX : fourth P.X ≤ F^2 := hfourth
  have hZ : sizeSq P.Z ≤ D^2 := (sizeSq_ratios (angleField θ)).trans_le hangle
  have hU : sizeSq P.U ≤ E^2 := (sizeSq_ratios U).trans_le hcenter
  have hden : 0 ≤ 2/(1-x^2) := by
    have h₁ : 0 < 1 - x^2 := by nlinarith only [pd.small,pd.positive]
    positivity
  have hmix := mul_le_mul_of_nonneg_left
    (add_le_add (Frozen.mixed_bound hX hZ hF hD)
      (mul_le_mul_of_nonneg_left (Frozen.mixed_bound hX hU hF hE) pd.positive)) hden
  have hmodel : P.model - 2*P.cross = _ := ref_model hn hm hp ha hu
  have hlin : P.linear = _ := ref_linear hm hp hx hu
  have hreal : realSq P.Z = realEnergy (angleField θ) := realSq_ratios _
  have himag : imagSq P.Z = imagEnergy (angleField θ) := imagSq_ratios _
  have hreal' : realSq P.U = realEnergy U := realSq_ratios _
  have himag' : imagSq P.U = imagEnergy U := imagSq_ratios _
  have hb := disk_bound pd hP
  rw [hobj, hlin, hreal, himag, hreal', himag'] at hb
  linarith only [hb, hmodel, hX, hmix]

theorem filter_log {n m : ℕ} [NeZero n] (hn : 6 ≤ n) (hm : n = 2*m)
    {f : Fin n → ℝ} (ha : Tail.AntiField f m)
    {U : ZMod n → ℂ} (hu : ∀ i, U (i+m) = U i)
    {θ : ZMod n → ℝ} (hp : ∀ i, θ (i+m) = θ i)
    {z : ZMod n → ℂ} (hz : ∀ i, z i = Spectral.w i + Spectral.angleField θ i +
      (Tail.complete n f i + U i))
    {b R x d h L K c l k : ℝ} (pd : DiskPrice b R x d h L K c l k)
    (hf : ∀ p : Tail.Pair n, ‖Tail.ratios (Tail.complete n f) p‖ ≤ x)
    (hc : ∀ p : Tail.Pair n, Tail.ratios z p ≠ 0 ∧
      ‖Tail.ratios z p‖ ≤ R ∧ |(Tail.ratios z p).arg| ≤ b)
    {F D E : ℝ} (hF : 0 ≤ F) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hfourth : x^2 * Spectral.energy (Tail.complete n f) ≤ F^2)
    (hangle : Spectral.energy (Spectral.angleField θ) ≤ D^2)
    (hcenter : Spectral.energy U ≤ E^2) :
    (∑ p : Tail.Pair n, 2 * Real.log ‖Tail.ratios z p‖) ≤
      Box.V f + Tail.mean (fun i ↦ Box.T f i * Tail.radial U i) +
      F^2/2 + 2/(1-x^2) * (F*D + x*(F*E)) +
      ((∑ a, ∑ i, (Spectral.chord (Spectral.angleField θ) a i).re) +
        k * Spectral.imagEnergy (Spectral.angleField θ) - l * Spectral.realEnergy (Spectral.angleField θ)) +
      (k * Spectral.imagEnergy U - l * Spectral.realEnergy U) := by
  exact filter_log_fourth hn hm ha hu hp hz pd hf hc hF hD hE
    (Frozen.fourth_bound hf (sizeSq_ratios _).le hfourth) hangle hcenter

end Erdos1045.Filters
