module

public import Diameter.Defs
public import Diameter.TailFilter
public import Diameter.FiltersPeak
public import Diameter.FiltersPriced
public import Diameter.FiltersRates
import Diameter.BuildAfterBoxAngle

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Filters

open Tail Real

theorem forced_box_exact {n m : ℕ} [NeZero n] {G H τ δ b R P : ℝ} {s : Fin n → Bool} {q : Band ℝ}
    (hn : 34 ≤ n) (hm : n = 2*m) (rates : Rates n G H)
    (hp : 0 ≤ P) (hp' : P^2 = 2 * ‖Tail.first (Box.field s)‖^2)
    (ha : Tail.AntiField (Box.field s) m) (hq : q.Priced n G τ δ b R) (he : P ≤ q.hi)
    {U : ZMod n → ℂ} (hu : ∀ i, U (i+m) = U i)
    {ξ W : ℝ} (hr : 0 ≤ ξ) (hr' : ξ^2 = Tail.mean (fun i => (Tail.radial U i)^2))
    (hw : 0 ≤ W) (hw' : W^2 = Spectral.V (Tail.edgeReal U)) :
    let X := Tail.complete n (Box.field s)
    (∀ p : Tail.Pair n, ‖Tail.ratios X p‖ ≤ q.x) ∧
    Spectral.energy X ≤ q.K * Box.score s + P^2/2 ∧
    Spectral.energy U ≤ (1.253*W+0.708*ξ)^2 ∧
    Frozen.RMS (Tail.transverse (X+U)) (P + ξ + q.v*W) := by
  have hv (i : ℕ) (hi : Box.active n i) : 2 ≤ q.v^2 * Box.gamma n i :=
    (rates.floor i hi).trans (mul_le_mul_of_nonneg_right hq.free (Box.gamma_nonneg _ _))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := center_estimates (by omega) hm rates.coeff hq.positive
    hq.odd.weight hq.odd.factor (hq.pair.trans (by norm_num))
    (by norm_num : (0:ℝ) ≤ 1.253) (hq.pair.trans (by norm_num)) hq.mass hq.v₀ hv
    ha hp hp' hu hr hr' hw hw'
  refine ⟨?_, h₁, h₃,h₄⟩
  have hm' := (completion hm (by omega) ha).1
  have hi (i : ZMod n) : |edgeImag (complete n (Box.field s)) i| ≤ 1.572 := by
    rw [complete_imag hm (by omega) ha, abs_neg, grid]
    rcases Box.field_sign s ((ZMod.finEquiv n).symm i) with h | h
    · rw [h, abs_of_pos rates.low]
      exact rates.high
    · rw [h, abs_neg, abs_of_pos rates.low]
      exact rates.high
  intro p
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos n) : (0:ℝ) < n)
  refine (center_peak hm (by omega) hm' h₂ hi p.val.1 p.val.2).trans ?_
  apply le_of_sq_le_sq _ (mul_nonneg (Nat.cast_nonneg _) hq.disk.positive)
  rw [mul_pow, sq_sqrt (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp he 2)
      (by norm_num))) (sq_nonneg _)) hq.peak

theorem forced_box {n m : ℕ} [NeZero n] {G H τ δ b R P : ℝ} {s : Fin n → Bool} {q : Band ℝ}
    (hn : 34 ≤ n) (hm : n = 2*m) (rates : Rates n G H)
    (hp : 0 ≤ P) (hp' : P^2 = 2 * ‖Tail.first (Box.field s)‖^2)
    (ha : Tail.AntiField (Box.field s) m) (hq : q.Priced n G τ δ b R) (he : q.Effective s P)
    {U : ZMod n → ℂ} (hu : ∀ i, U (i+m) = U i)
    {ξ W : ℝ} (hr : 0 ≤ ξ) (hr' : ξ^2 = Tail.mean (fun i => (Tail.radial U i)^2))
    (hw : 0 ≤ W) (hw' : W^2 = Spectral.V (Tail.edgeReal U)) :
    let X := Tail.complete n (Box.field s)
    (∀ p : Tail.Pair n, ‖Tail.ratios X p‖ ≤ q.x) ∧
    ((n:ℝ)*q.x)^2 * Spectral.energy X ≤ q.F^2 ∧
    Spectral.energy U ≤ (1.253*W+0.708*ξ)^2 ∧
    Frozen.RMS (Tail.transverse (X+U)) (P + ξ + q.v*W) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := forced_box_exact hn hm rates hp hp' ha hq he.high
    hu hr hr' hw hw'
  exact ⟨h₁, (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans he.fourth, h₃, h₄⟩

end Erdos1045.Filters
